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
    if len(modules) != 33 or len(names) != 642 or len(set(names)) != len(names):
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
    integers.scalar_controls(project, flavor, capture)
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
    ("ldr_uoff", "0x3940_0000", "0x3900_0000"),
    ("str_uoff", "0x3900_0000", "0x3800_0000"),
    ("ldur", "0x3840_0000", "0x3840_0400"),
    ("stur", "0x3800_0000", "0x3800_0400"),
    ("ldp_post", "0xA8C0_0000", "0xA880_0000"),
    ("stp_off", "0xA900_0000", "0xA900_8000"),
    ("ldp_off", "0xA940_0000", "0xA940_8000"),
    ("csel", "0x9A80_0000", "0x9A80_0400"),
    ("cset", "0x9A9F_07E0", "0x9A9F_03E0"),
    ("cbz", "0xB400_0000", "0x3400_0000"),
    ("cbnz", "0xB500_0000", "0x3500_0000"),
    ("movz", "0xD280_0000", "0x5280_0000"),
    ("movn", "0x9280_0000", "0x1280_0000"),
    ("movk", "0xF280_0000", "0x7280_0000"),
)


def _check_failures(case, names, result):
    # FADD splits on its precision flag and CNT changes two bits. Both emit
    # two contradictions, which could hide missing failures in a global tally.
    expected = {}
    for name in names:
        start = case.index(":= by", case.index(f"theorem {name} "))
        line = case.count("\n", 0, start) + 1
        if name in ("stp_off", "ldp_off"):
            # Setting instruction bit 15 forces the low displacement bit high.
            expected[line] = ["offset_words[0] = true"]
        else:
            expected[line] = ["False"] * (2 if name in ("fadd", "cnt_8b") else 1)
    errors = list(re.finditer(r"^Challenge.lean:(\d+):\d+: error: (.*)$", result.stdout, re.M))
    if result.returncode != 1 or len(errors) != len(names):
        raise ValueError(f"unexpected mutation diagnostics\n{result.stdout[-900:]}")
    for i, error in enumerate(errors):
        end = errors[i + 1].start() if i + 1 < len(errors) else len(result.stdout)
        goals = re.findall(r"^⊢ (.*)$", result.stdout[error.end():end], re.M)
        if error[2] != "unsolved goals" or goals != expected.pop(int(error[1]), None):
            raise ValueError(f"unexpected mutation failure at {error[1]}: {error[2]} {goals}")


def controls(project, text):
    names = {name for name, _, _ in MUTATIONS}
    # Run a clean control in precisely the same environment before changing anything.
    spec = layouts.generate(encoder.parse(text), names)
    for altered in (False, True):
        source = text
        if altered:
            for _, old, _ in MUTATIONS:
                if text.count(old) != 1:
                    raise ValueError(f"expected one occurrence of {old}")
            # Simultaneous substitution prevents a changed opcode from being changed again.
            changes = {old: new for _, old, new in MUTATIONS}
            source = re.sub("|".join(changes), lambda m: changes[m[0]], text)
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
        _check_failures(case, names, result)
    print(f"PASS Lean rejected {len(names)} changed encodings at the expected field proofs", flush=True)
