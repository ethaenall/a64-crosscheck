# SPDX-License-Identifier: Apache-2.0
"""Build in isolated Lake projects. All proofs are replayed from an empty kernel."""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

import encoder
import layouts
import reference
from oracle import integers

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "proofs"))
from verify import ALLOWED, models, prepare, run

MODEL = {
    "open": "3ec0f59525d1cc8b8de144ded0d06c75c0f0150217384151142c51efc2a365ab",
    "foundation": "d6a126a08aa5a8a123f68f93ca77922b29f2cc985031eaff45770d4ab0d615a9",
}
LIB = """
[[lean_lib]]
name = "{name}"
srcDir = "test"
globs = ["{name}.+"]
"""


def stage(project, model, flavor, functions, rows):
    prepare(project, model, flavor)
    if models.fingerprint(project, core_only=True) != MODEL[flavor]:
        raise ValueError(f"expected pinned {flavor} A64 sources")
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise ValueError("expected Lean 4.33.1 toolchain")
    with (project / "lakefile.toml").open("a", encoding="utf-8") as config:
        for name in ("Compiled", "Backend"):
            config.write(LIB.format(name=name))
        config.write('\n[[lean_exe]]\nname = "integer-probe"\nroot = "Probe"\n')
    (project / "Probe.lean").write_text(
        "import Backend.Probe\ndef main : IO Unit := Backend.Probe.check\n", encoding="utf-8")
    compiled = project / "test/Compiled"
    shutil.copytree(HERE.parent / "compiler/Compiled", compiled)
    shutil.copyfile(HERE.parent / "compiler" / flavor / "Pair.lean", compiled / "Pair.lean")
    dest = project / "test/Backend"
    shutil.copytree(HERE / "Backend", dest)
    for name, text in (("Generated", encoder.translate(functions)),
                       ("Layout", layouts.generate(functions)),
                       ("Assembled", reference.assembled(functions, rows)),
                       ("Plans", reference.constants()),
                       ("Sites", reference.branches())):
        (dest / f"{name}.lean").write_text(text, encoding="utf-8")
    version = run(project, "lake", "env", "lean", "--version").splitlines()[-1]
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"wrong Lean version {version}")
    return dest


def audit(project, flavor):
    modules, names = [], []
    for file in sorted((project / "test/Backend").glob("*.lean")):
        text = file.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|bv_decide)\b", text):
            raise ValueError(f"disallowed proof shortcut in {file.name}")
        module = f"Backend.{file.stem}"
        modules.append(module)
        namespace = "Backend" if file.stem == "Fields" else module
        names.extend(f"{namespace}.{n}" for n in re.findall(r"^theorem (\w+)", text, re.M))
    if len(modules) != 25 or len(names) != 600 or len(set(names)) != len(names):
        raise ValueError(f"unexpected {len(modules)} modules and {len(names)} theorems")
    replay = run(project, "lake", "env", "leanchecker", "-v", "Backend")
    if set(re.findall(r"^replaying (Backend\.\w+)$", replay, re.M)) != set(modules):
        raise ValueError(f"incomplete replay for {flavor}")
    imports = "".join(f"import {m}\n" for m in modules)
    source = imports + "".join(f"#print axioms {n}\n" for n in names)
    (project / "Audit.lean").write_text(source, encoding="utf-8")
    report = run(project, "lake", "env", "lean", "-DwarningAsError=true",
                 "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    used = set()
    for name in names:
        line = re.search(rf"^'{re.escape(name)}' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", report, re.M)
        if not line:
            raise ValueError(f"missing dependency audit for {name}")
        if line[1]:
            used.update(a.strip() for a in line[1].split(","))
    if used - ALLOWED:
        raise ValueError(f"unexpected axioms {sorted(used - ALLOWED)}")
    print(f"PASS {flavor} {len(modules)} modules, {len(names)} theorem audits, {sorted(used)}", flush=True)
    run(project, "lake", "env", "leanchecker", "--fresh", "Audit")
    print(f"PASS {flavor} replay including imports from an empty kernel", flush=True)


def verify(project, model, flavor, functions, rows, capture):
    stage(project, model, flavor, functions, rows)
    run(project, "lake", "build", "A64", "A64Test", "Mixed", "Compiled", "Backend", "integer-probe")
    print(f"PASS {flavor} built model tests, linked example and backend proofs", flush=True)
    integers.missing_store_control(project, flavor, capture)
    integers.compare(project, flavor, capture)
    audit(project, flavor)


# Change only implementation expressions. All expected layouts stay fixed.
MUTATIONS = (
    ("add_reg", "0x8B00_0000", "0xCB00_0000"),
    ("bl_rel", "0x9400_0000", "0x1400_0000"),
    ("stp_pre", "0xA980_0000", "0xA900_0000"),
    ("swpal", "0x38E0_8000", "0x38E0_0000"),
    ("fadd", "0x1E20_2800", "0x1E20_3800"),
    ("cnt_8b", "0x0E20_5800", "0x0E20_5400"),
    ("adr", "0x1000_0000", "0x9000_0000"),
    ("blr", "0xD63F_0000", "0xD61F_0000"),
    ("sdiv", "0x9AC0_0C00", "0x9AC0_0800"),
    ("msub", "0x9B00_8000", "0x9B00_0000"),
    ("sbfm64", "0x9340_0000", "0xD340_0000"),
    ("rorv", "0x9AC0_2C00", "0x9AC0_2800"),
)


def controls(project, text):
    names = {name for name, _, _ in MUTATIONS}
    # Run a clean control in precisely the same environment before changing anything.
    spec = layouts.generate(encoder.parse(text), names)
    for altered in (False, True):
        source = text
        if altered:
            for _, old, new in MUTATIONS:
                if source.count(old) != 1:
                    raise ValueError(f"expected one occurrence of {old}")
                source = source.replace(old, new)
        implementation = encoder.translate(encoder.parse(source))
        case = spec.replace("import Backend.Generated", implementation)
        source_file = project / "Challenge.lean"
        source_file.write_text(case, encoding="utf-8")
        cmd = ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", source_file.name]
        result = subprocess.run(cmd, cwd=project, timeout=180,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if not altered:
            if result.returncode:
                raise RuntimeError(result.stdout[-1500:])
            continue
        errors = re.findall(r"^Challenge.lean:(\d+):\d+: error: (.*)$", result.stdout, re.M)
        expected = {case.count("\n", 0, case.index(":= by", case.index(f"theorem {name} "))) + 1
                    for name in names}
        if (result.returncode != 1 or len(errors) != len(names)
                or {int(n) for n, _ in errors} != expected
                or any(error != "unsolved goals" for _, error in errors)
                or result.stdout.count("⊢ False") < len(names)):
            raise ValueError(f"unexpected mutation diagnostics {errors}\n{result.stdout[-900:]}")
    print(f"PASS Lean rejected {len(names)} changed opcodes at the expected field proofs", flush=True)
