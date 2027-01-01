#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the recorded Open Rattle instructions with Lean, Apple silicon, or both."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_cases as b
import check


def distance_words(source):
    """Read only the 26 literal instructions covered by the linked_words theorem."""
    bodies = re.findall(r"\bfnWords\s*=\s*#\[([^\]]*)\]", source)
    b.require(len(bodies) == 1, "expected one distance body")
    words = [word.strip() for word in bodies[0].split(",")]
    b.require(len(words) == 26 and all(re.fullmatch(r"0x[0-9a-f]{8}", w) for w in words),
              "malformed distance instructions")
    return [int(word, 16) for word in words]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path, nargs="?", help="Open Rattle checkout or arm64-model directory")
    parser.add_argument("--native", action="store_true", help="run the reviewed body on Apple silicon")
    args = parser.parse_args()
    if not args.model and not args.native:
        parser.error("provide the pinned model for Lean or --native for Apple silicon")
    if args.native and any(k.startswith("DYLD_") for k in os.environ):
        parser.error("remove DYLD overrides before native execution")
    spec = json.loads((b.HERE / "paths.json").read_text(encoding="utf-8"))
    b.require(spec["model"] == check.MODELS["current"], "unexpected model")
    source = b.reviewed_source(spec["images"])
    with tempfile.TemporaryDirectory(prefix="A64 replay ") as tmp:
        work = Path(tmp)
        if args.model:
            check.prove(work, "open", args.model.resolve(), source, model_key="current")
        if args.native:
            observer = work / "observer"
            observer.mkdir()
            # exercise checks every word against a separate allowlist before assembly.
            n = check.exercise(observer, distance_words(source), [(x, y) for _, x, y, _ in b.CASES])
            b.require(n == 103175, "unexpected native case count")
            print(f"PASS {n} native 64-bit results, X19-X29 and SP")
    print("Replayed recorded words only. No compiler archive was built or verified.")


if __name__ == "__main__":
    main()
