#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build and replay the mixed-function proofs against trusted local Lean sources."""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from compare import compare
from controls import controls

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from a64check import corpus, models

PROJECT = """name = "crosscheckproof"
leanOptions = { autoImplicit = false, warningAsError = true }

[[lean_lib]]
name = "A64"
globs = ["A64.*"]

[[lean_lib]]
name = "A64Test"
srcDir = "test"
globs = ["A64Test.+"]

[[lean_lib]]
name = "Mixed"
srcDir = "test"
globs = ["Mixed.+"]

[[lean_exe]]
name = "a64-crosscheck"
root = "Crosscheck"
"""
COMMON = (
    "bl16_decode", "bl16_step", "bl16_preserves",
    "replay_correct", "image_size", "image_correct", "correct", "noEarlyReturn", "budget", "eval_iterative",
    "emit_words", "pack_unpack", "unpack_pack", "plus_correct", "minus_correct",
    "cmp_eq", "cmp_lt", "cmp_cs", "prefix_correct", "frame", "loadedImage",
)
LEGACY = ("conservative", "legacy_pre", "legacy_post", "legacy_correct")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(project, *args):
    task = subprocess.run(args, cwd=project, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=900)
    if task.returncode:
        raise RuntimeError(f"{' '.join(args)} failed\n{task.stdout[-3500:]}")
    return task.stdout


def prepare(project, model, flavor):
    if (model / "arm64-model").is_dir():
        model = model / "arm64-model"
    project.mkdir()
    for file in ("lean-toolchain", "A64.lean"):
        shutil.copyfile(model / file, project / file)
    for directory in ("A64", "test/A64Test"):
        for source in (model / directory).rglob("*.lean"):
            dest = project / source.relative_to(model)
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(source, dest)
    for name in ("cases.tsv", "crosscheck.txt"):
        fixture = Path("test/hardware") / name
        if (model / fixture).is_file():
            (project / fixture).parent.mkdir(exist_ok=True)
            shutil.copyfile(model / fixture, project / fixture)
    # The newer Open model writes aligned cells. Select the matching
    # proof, then let Lean check it against the actual model definitions.
    execution = project / "A64/Exec.lean"
    if flavor == "open" and execution.is_file():
        if re.search(r"^def store ", execution.read_text(encoding="utf-8"), re.M):
            flavor = "open-aligned"
    mixed = project / "test/Mixed"
    mixed.mkdir()
    for folder in ("Mixed", flavor):
        for source in (HERE / folder).glob("*.lean"):
            shutil.copyfile(source, mixed / source.name)
    shutil.copyfile(models.ADAPTER, project / "Crosscheck.lean")
    (project / "lakefile.toml").write_text(PROJECT, encoding="utf-8")


def audit(project, flavor, fresh):
    run(project, "lake", "build", "A64", "A64Test", "Mixed", "a64-crosscheck")
    replay = run(project, "lake", "env", "leanchecker", "-v", "Mixed")
    modules = {f"Mixed.{p.stem}" for p in (project / "test/Mixed").glob("*.lean")}
    if set(re.findall(r"^replaying (Mixed\.\w+)$", replay, re.M)) != modules:
        raise ValueError("incomplete module replay")
    imports = "import Mixed.Call\nimport Mixed.Replay\nimport Mixed.Loop\n"
    names = COMMON
    if flavor == "foundation":
        imports += "import Mixed.Legacy\n"
        names += LEGACY
    audit_file = imports + "".join(f"#print axioms Mixed.{name}\n" for name in names)
    (project / "Audit.lean").write_text(audit_file, encoding="utf-8")
    report = run(project, "lake", "env", "lean", "-DwarningAsError=true",
                 "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    used = set()
    for name in names:
        line = re.search(rf"^'Mixed\.{name}' depends on axioms: \[([^\]]*)\]$",
                         report, re.MULTILINE)
        if not line:
            raise ValueError(f"missing dependency report for {name}")
        used.update(s.strip() for s in line[1].split(",") if s.strip())
    if used - ALLOWED:
        raise ValueError(f"unexpected axioms {sorted(used - ALLOWED)}")
    print(f"PASS {flavor}: {len(modules)} modules replayed, {len(names)} theorem audits, "
          f"axioms {sorted(used)}", flush=True)
    if fresh:
        run(project, "lake", "env", "leanchecker", "--fresh", "Audit")
        print(f"PASS {flavor}: fresh kernel replay including imports", flush=True)


def assumptions(batch, flavor):
    """Check the address hypotheses against this run before discarding addresses."""
    limit = 2**55 if flavor == "open" else 2**64
    for i, program in enumerate(batch.programs, 1):
        end = program.pc + 4 * len(program.words)
        if program.pc % 4 or not 0 <= program.pc < end <= limit:
            raise ValueError(f"program {i} violates the code placement requirement")
        for j, trial in enumerate(program.trials, 1):
            sp, _, lr = trial.args[3:]
            if (not 16 * program.ops.count("c") <= sp < limit or sp % 16
                    or not 0 <= lr < limit or lr % 4 or program.pc <= lr < end):
                raise ValueError(f"program {i}, case {j} violates stack or return bounds")


def check_recording(path, projects, live):
    batch = corpus.replay(path)
    if live:
        observed = corpus.collect(batch.plan, hardware=True)
        if observed.portable() != batch.portable():
            raise ValueError("fresh native observations differ from recording")
        batch = observed
    for flavor, project in projects.items():
        assumptions(batch, flavor)
        total, steps = compare(project, batch)
        models.check(project / ".lake/build/bin/a64-crosscheck", batch)
        mode = "live" if live else "replay"
        print(f"PASS {flavor} {mode} {path.name}: {total} cases, {steps} steps "
              "(addresses, linked words, result, flags, step count, machine state)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--open", type=Path, help="Open Rattle checkout or arm64-model")
    parser.add_argument("--foundation", type=Path, help="Foundation checkout or arm64-model")
    parser.add_argument("--controls", action="store_true", help="also reject five branch errors and two faulty BL models")
    parser.add_argument("--fresh", action="store_true", help="also replay all imported constants")
    parser.add_argument("--live", action="store_true", help="recapture on ARM64 and verify live addresses")
    parser.add_argument("recordings", type=Path, nargs="*", help="default is the bundled sample")
    args = parser.parse_args()
    if not (args.open or args.foundation):
        parser.error("supply --open or --foundation or both")
    with tempfile.TemporaryDirectory(prefix="a64-proof-") as tmp:
        projects = {}
        for flavor, model in (("foundation", args.foundation), ("open", args.open)):
            if model:
                project = Path(tmp) / flavor
                prepare(project, model, flavor)
                audit(project, flavor, args.fresh)
                projects[flavor] = project
        for path in args.recordings or [HERE.parent / "a64check/sample.json"]:
            check_recording(path, projects, args.live)
        if args.controls:
            for project in projects.values():
                controls(project, run)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"Verification failed. {exc}")
