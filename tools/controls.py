#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plant one model error at a time. Only the expected result mismatch counts."""

from __future__ import annotations

import argparse
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from a64check.corpus import Plan, collect
from a64check.reduce import minimize
from a64check.models import build, check, source_files


# Name, exact source in A64/Exec.lean, replacement, first failing program, field.
# The BL change skips the caller's ADD. With zero operands its result agrees
# by accident, so the dynamic instruction count has to catch it.
CONTROLS = (
    ("carry at overflow",
     "a.toNat + b.toNat + cin ≥ 2 ^ 64",
     "a.toNat + b.toNat + cin > 2 ^ 64", "p", "nzcv"),
    ("signed branch ignores overflow",
     "| 5 => f.n == f.v", "| 5 => !f.n", "l", "x0"),
    ("carry branch excludes equal",
     "| 1 => f.c", "| 1 => f.c && !f.z", "b", "x0"),
    ("CMP discards flags along with the result",
     "let b := readReg s rm <<< amt\n    writeReg { nextPc s with flags := addFlags a (~~~b) 1 }",
     "let b := readReg s rm <<< amt\n    writeReg { nextPc s with flags := "
     "if rd.val == 31 then s.flags else addFlags a (~~~b) 1 }", "v", "nzcv"),
    ("CBZ tests the low half only",
     "if readReg s rt == 0 then", "if (readReg s rt).setWidth 32 == 0 then", "z", "x0"),
    ("BL skips the return site",
     "30 (s.pc + 4)", "30 (s.pc + 8)", "c", "steps"),
)


def run(model: Path, root: Path) -> None:
    # Copy the same sources the build uses, without caches or build hooks.
    work = root / "sources"
    for path, src in source_files(model):
        if path == Path("Crosscheck.lean"):
            path = Path("test") / path
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, work / path)
    execution = work / "A64/Exec.lean"
    original = execution.read_text(encoding="utf-8")
    batch = collect(Plan(23, 32, 16), hardware=False)
    with tempfile.TemporaryDirectory(dir=root) as out:
        check(build(work, Path(out)), batch)
    print("Original model passed all 512 cases", flush=True)

    for name, old, new, program, field in CONTROLS:
        if original.count(old) != 1 or new == old:
            raise ValueError(f"{name} needs exactly one matching source location")
        execution.write_text(original.replace(old, new), encoding="utf-8")
        with tempfile.TemporaryDirectory(dir=root) as out:
            binary = build(work, Path(out))
            try:
                check(binary, batch)
            except ValueError as exc:
                message = str(exc)
                if f"({program!r}), input " not in message or f" mismatch in {field} " not in message:
                    raise
                print(f"Caught {name} — {message}", flush=True)
            else:
                raise RuntimeError(f"The suite missed {name}")
            if field == "steps" and program == "c":
                # Same planted BL error, but start from 32 nested calls.
                report = minimize(binary, batch, function=17, case=1)
                if (report["field"] != "steps" or report["original"]["words"] != 193
                        or report["reduced"] != dict(operations="c", words=7, expected=7, actual=6)):
                    raise RuntimeError("failed to isolate the skipped addition")
                print("Reduced 32 nested calls to one. Expected 7 steps, observed 6.")
    print(f"Caught {len(CONTROLS)} of {len(CONTROLS)} model errors")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path, help="a trusted arm64-model directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a64-controls-") as directory:
        run(args.model, Path(directory))


if __name__ == "__main__":
    main()
