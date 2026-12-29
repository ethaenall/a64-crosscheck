#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check Rattle's real macOS output with both Rattle A64 models."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_cases import (CASES, HERE, mutation_checks, observations, programs, require,
                         replace_once, run_images)
import choices
from hardware.native import exercise

sys.path.insert(0, str(HERE.parent / "proofs"))
from verify import ALLOWED, models, prepare, run

MODELS = {
    "open": "3ec0f59525d1cc8b8de144ded0d06c75c0f0150217384151142c51efc2a365ab",
    "foundation": "d6a126a08aa5a8a123f68f93ca77922b29f2cc985031eaff45770d4ab0d615a9",
}
THEOREMS = (
    "linked_words", "main_calls", "distance_back", "main_returns", "call_loaded",
    "main_guard", "nested_guard", "exact_fit", "saved", "restoredAbove", "returned",
    "restored", "other", "untouched", "outside", "guard_failure", "distance_correct", "linked_correct",
    "Pair.slotLow", "Pair.apart", "Pair.pairRead", "Pair.pairAfter",
    "returned_one", "choice_correct", "words_minimum", "words_maximum", "choice_called",
    "choice_loaded", "choice_main_returns", "linked_minimum", "linked_maximum",
) + tuple("run_" + case[0] for case in CASES)


def controls(project, source, choice):
    # The first three changes break word identity. The other two keep the program
    # intact but claim a false caller result or wrong number of steps.
    for old, new, theorem in (
        ("0xaa1403f3", "0xaa1403f2", "words_minimum"),
        ("0xaa1303f4", "0xaa1303f5", "words_maximum"),
        ("0xcb130280", "0xcb140260", "linked_words"),
        ("19 61 0x10000c02c 1 :=", "19 61 0x10000c02c 42 :=", "run_mismatch"),
        ("mainWords 0x10000c784 10 22 11 =", "mainWords 0x10000c784 10 21 11 =", "run_base"),
    ):
        wrong = replace_once(choice if theorem.startswith("words_") else source, old, new)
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
    for file in compiled.glob("*.lean"):
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|bv_decide)\b", file.read_text()):
            raise ValueError(f"disallowed proof shortcut in {file.name}")
    run(project, "lake", "build", "A64", "A64Test", "Mixed", "Compiled")
    replay = run(project, "lake", "env", "leanchecker", "-v", "Compiled")
    modules = {"Compiled." + module.stem for module in compiled.glob("*.lean")}
    require(set(re.findall(r"^replaying (Compiled\.\w+)$", replay, re.M)) == modules,
            f"incomplete module replay for {flavor}")
    audit = "import Compiled.Linked\nimport Compiled.ChoiceLinked\nimport Compiled.Extracted\n"
    audit += "".join(f"#print axioms Compiled.{name}\n" for name in THEOREMS)
    (project / "Audit.lean").write_text(audit, encoding="utf-8")
    report = run(project, "lake", "env", "lean", "-DwarningAsError=true",
                 "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    used = set()
    for name in THEOREMS:
        line = re.search(rf"^'Compiled\.{re.escape(name)}' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", report, re.M)
        require(line, f"{flavor} missing dependency report for {name}")
        if line[1]:
            used.update(s.strip() for s in line[1].split(","))
    require(not used - ALLOWED, f"{flavor} unexpected axioms {sorted(used - ALLOWED)}")
    print(f"PASS {flavor} {len(modules)} proof modules replayed, {len(THEOREMS)} theorem audits, "
          f"axioms {sorted(used)}", flush=True)
    controls(project, source, (compiled / "ChoiceWords.lean").read_text())
    print(f"PASS {flavor} Lean rejected three wrong words, status and step count", flush=True)
    run(project, "lake", "env", "leanchecker", "--fresh", "Audit")
    print(f"PASS {flavor} fresh kernel replay including imports", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--compiler", type=Path, help="trusted Mac port checkout")
    mode.add_argument("--replay", action="store_true",
                      help="check only the archived words in Lean, without compiling or executing")
    for flavor in MODELS:
        parser.add_argument("--" + flavor, type=Path, required=True, help="local model source tree")
    args = parser.parse_args()
    if args.replay:
        source = (HERE / "Compiled/Extracted.lean").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            for flavor in MODELS:
                prove(Path(tmp), flavor, getattr(args, flavor).resolve(), source)
        return
    require(platform.system() == "Darwin" and platform.machine() == "arm64",
            "use a native Apple silicon Python process")
    with tempfile.TemporaryDirectory(prefix="rattle-arm64-") as tmp:
        work = Path(tmp).resolve()
        images = programs(args.compiler.resolve(), work)
        source = observations(images)
        require(source == (HERE / "Compiled/Extracted.lean").read_text(encoding="utf-8"),
                "linked words or call targets changed, review the new output before use")
        mutation_checks(images, source)
        selections = choices.programs(args.compiler.resolve(), work)
        choice = choices.observations(selections)
        require(choice == (HERE / "Compiled/ChoiceWords.lean").read_text(encoding="utf-8"),
                "choice programs changed, review the new output before use")
        choices.mutation_checks(selections, choice)
        with ThreadPoolExecutor(max_workers=2) as pool:
            tasks = [pool.submit(prove, work, key, getattr(args, key).resolve(), source)
                     for key in MODELS]
            for task in tasks:
                task.result()
        run_images(images)
        native = work / "native"
        native.mkdir()
        count = exercise(native, list(images[0].fn), [(i.a, i.b) for i in images])
        require(count == 103175, "unexpected native case count")
        for image, (name, x, y, reference) in zip(selections, choices.CASES):
            run_images([image], reference)
            folder = work / ("native-" + name)
            folder.mkdir()
            calls = exercise(folder, list(image.fn), [(x, y)], function=name)
            require(calls == 103175, f"unexpected {name} case count")
            count += calls
        print(f"PASS {count} native full-width results, X19–X29 and SP checked after every call")


if __name__ == "__main__":
    main()
