# SPDX-License-Identifier: Apache-2.0
"""Reject a wrong branch specification only after it successfully builds."""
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
