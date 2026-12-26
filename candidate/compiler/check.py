#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check Rattle's real macOS output with Foundation’s A64 model."""
from __future__ import annotations

import re
import shutil
import subprocess
import sys

from build_cases import CASES, HERE, require, replace_once
from hardware.native import exercise

sys.path.insert(0, str(HERE.parent.parent / "proofs"))
from verify import ALLOWED, models, prepare, run

MODELS = {
    "open": "3ec0f59525d1cc8b8de144ded0d06c75c0f0150217384151142c51efc2a365ab",
    "foundation": "d6a126a08aa5a8a123f68f93ca77922b29f2cc985031eaff45770d4ab0d615a9",
}
THEOREMS = (
    "xor_correct", "and_correct", "linked_words", "main_calls", "distance_back", "main_returns", "call_loaded",
    "main_guard", "nested_guard", "exact_fit", "saved", "restoredAbove", "returned",
    "untouched", "outside", "guard_equiv", "guard_failure", "distance_correct", "linked_correct",
) + tuple("run_" + case[0] for case in CASES)


def controls(project, source):
    # The first change breaks word identity. The other two keep the program
    # intact but claim a false caller result or wrong number of steps.
    for old, new, theorem in (
        ("0xcb130280", "0xcb140260", "linked_words"),
        ("19 61 0x10000c02c 1 :=", "19 61 0x10000c02c 42 :=", "run_mismatch"),
        ("mainWords 0x10000c7cc 10 22 11 =", "mainWords 0x10000c7cc 10 21 11 =", "run_base"),
    ):
        wrong = replace_once(source, old, new)
        start = wrong.index(f"theorem {theorem} :")
        line = wrong.count("\n", 0, wrong.index("decide +kernel", start)) + 1
        (project / "Wrong.lean").write_text(wrong, encoding="utf-8")
        task = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Wrong.lean"],
                              cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=120)
        require(task.returncode == 1 and task.stdout.count("error:") == 1 and
                f"Wrong.lean:{line}:2: error: Tactic `decide` proved" in task.stdout and
                "is false" in task.stdout, f"bad control {theorem}\n{task.stdout[-900:]}")


def prove(work, flavor, original, source):
    project = work / flavor
    prepare(project, original, flavor)
    require(models.fingerprint(project, core_only=True) == MODELS[flavor],
            f"wrong A64 sources for {flavor}")
    require((project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            f"wrong toolchain pin for {flavor}")
    version = run(project, "lake", "env", "lean", "--version")
    require(version.splitlines()[-1].startswith("Lean (version 4.33.1,"), f"unexpected Lean version {version}")
    compiled = project / "test/Compiled"
    shutil.copytree(HERE / "Compiled", compiled)
    shutil.copyfile(HERE / flavor / "Pair.lean", compiled / "Pair.lean")
    (compiled / "Extracted.lean").write_text(source, encoding="utf-8")
    with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
        lakefile.write('\n[[lean_lib]]\nname = "Compiled"\nsrcDir = "test"\nglobs = ["Compiled.+"]\n')
    run(project, "lake", "build", "A64", "A64Test", "Mixed", "Compiled")
    replay = run(project, "lake", "env", "leanchecker", "-v", "Compiled")
    modules = {"Compiled." + module.stem for module in compiled.glob("*.lean")}
    require(set(re.findall(r"^replaying (Compiled\.\w+)$", replay, re.M)) == modules,
            f"incomplete module replay for {flavor}")
    audit = "import Compiled.Bitwise\nimport Compiled.Linked\nimport Compiled.Extracted\n"
    audit += "".join(f"#print axioms Compiled.{name}\n" for name in THEOREMS)
    (project / "Audit.lean").write_text(audit, encoding="utf-8")
    report = run(project, "lake", "env", "lean", "-DwarningAsError=true",
                 "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    used = set()
    for name in THEOREMS:
        line = re.search(rf"^'Compiled\.{name}' depends on axioms: \[([^\]]*)\]$", report, re.M)
        require(line, f"{flavor} missing dependency report for {name}")
        used.update(s.strip() for s in line[1].split(","))
    require(not used - ALLOWED, f"{flavor} unexpected axioms {sorted(used - ALLOWED)}")
    print(f"PASS {flavor} {len(modules)} proof modules replayed, {len(THEOREMS)} theorem audits, "
          f"axioms {sorted(used)}", flush=True)
    controls(project, source)
    print(f"PASS {flavor} Lean rejected the wrong word, status and step count", flush=True)
    run(project, "lake", "env", "leanchecker", "--fresh", "Audit")
    print(f"PASS {flavor} fresh kernel replay including imports", flush=True)
