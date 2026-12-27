# SPDX-License-Identifier: Apache-2.0
"""Reject faulty branch specifications and call models only after they build."""
import re
import subprocess

MISTAKES = (
    ("inverted EQ", "if f.z then", "if !f.z then"),
    ("LT ignores signed overflow", "if f.n != f.v then", "if f.n then"),
    ("CS excludes equality", "if f.c then", "if f.c && !f.z then"),
    ("CBZ checks only 32 bits", "if x == 0 then", "if x.setWidth 32 == 0 then"),
    ("wrong fall-through count", "(x + 1, f, 2)", "(x + 1, f, 1)"),
)


def controls(project, build):
    folder = project / "test/Mixed"
    source = folder / "Source.lean"
    spec = source.read_text(encoding="utf-8")
    proof = (folder / "Prefix.lean").read_text(encoding="utf-8").splitlines()
    start = next(n for n, s in enumerate(proof, 1) if s.startswith("private theorem branch "))
    end = next(n for n, s in enumerate(proof, 1) if s.startswith("theorem prefix_correct "))
    command = ["lake", "env", "lean", "-DwarningAsError=true", "test/Mixed/Prefix.lean"]
    build(project, *command)
    # The project is a private, temporary copy. Do not reuse a stale compiled
    # statement after changing the source. Never count a broken build as a catch.
    try:
        for name, old, new in MISTAKES:
            if spec.count(old) != 1:
                raise ValueError(f"ambiguous control: {name}")
            source.write_text(spec.replace(old, new), encoding="utf-8")
            build(project, "lake", "build", "Mixed.Source")
            result = subprocess.run(command, cwd=project, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=120)
            errors = re.findall(r"Prefix\.lean:(\d+):\d+: error:", result.stdout)
            if result.returncode != 1 or not any(start <= int(row) < end for row in errors):
                raise RuntimeError(f"wrong or missing rejection for {name}\n{result.stdout[:500]}")
            print(f"REJECTED {project.name}: {name}", flush=True)
    finally:
        source.write_text(spec, encoding="utf-8")
    build(project, "lake", "build", "Mixed.Prefix")
    build(project, *command)
    call_controls(project, build)


def call_controls(project, build):
    """Corrupt only the BL rule of the temporary model, one effect at a time."""
    source = project / "A64/Exec.lean"
    original = source.read_text(encoding="utf-8")
    rules = re.findall(r"^ +\| \.bl imm => .*", original, re.M)
    if len(rules) != 1 or original.count(rules[0]) != 1:
        raise ValueError("expected one BL rule")
    rule = rules[0]
    proof = (project / "test/Mixed/Call.lean").read_text(encoding="utf-8").splitlines()
    step = next(i for i, line in enumerate(proof) if line.startswith("theorem bl16_step "))
    end = next(i for i, line in enumerate(proof) if line.startswith("theorem bl16_preserves "))
    expected = [i + 1 for i in range(step, end) if proof[i].strip() == "rfl"]
    if len(expected) != 1:
        raise ValueError("expected one definitional equality in bl16_step")

    command = ["lake", "env", "lean", "-DwarningAsError=true", "test/Mixed/Call.lean"]
    build(project, *command)
    try:
        for name, old, new in (
            ("BL clears Z", "{ s with pc :=", "{ s with flags := { s.flags with z := false }, pc :="),
            ("BL links to PC + 8", "(s.pc + 4)", "(s.pc + 8)"),
        ):
            if rule.count(old) != 1:
                raise ValueError(f"ambiguous control: {name}")
            source.write_text(original.replace(rule, rule.replace(old, new)), encoding="utf-8")
            build(project, "lake", "build", "A64")
            result = subprocess.run(command, cwd=project, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=120)
            errors = re.findall(r"^test/Mixed/Call\.lean:(\d+):\d+: error: Tactic `rfl` failed",
                                result.stdout, re.M)
            if (result.returncode != 1 or errors != [str(expected[0])]
                    or result.stdout.count("error:") != 1):
                raise RuntimeError(f"wrong or missing rejection for {name}\n{result.stdout[:500]}")
            print(f"REJECTED {project.name}: {name}", flush=True)
    finally:
        source.write_text(original, encoding="utf-8")
        build(project, "lake", "build", "A64")
    build(project, *command)
