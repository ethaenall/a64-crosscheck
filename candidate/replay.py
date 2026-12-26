#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the checked-in words without a compiler. This does not attest a new binary."""
import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_candidate import b, check, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path, help="pinned Foundation checkout or arm64-model directory")
    parser.add_argument("--candidate", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    args = parser.parse_args()
    spec = manifest.read(args.candidate)
    b.require(check.MODELS["foundation"] == spec["model"], "unexpected model")
    with tempfile.TemporaryDirectory() as folder:
        check.prove(Path(folder), "foundation", args.model.resolve(),
                    manifest.distance_source(spec))


if __name__ == "__main__":
    main()
