#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Inspect a new trusted download without running it or adding it to the allowlist."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import manifest
import rattle_macos_archive as archive


def inspect(path, checksum, commit, previous):
    if not re.fullmatch("[a-f0-9]{40}", commit):
        raise ValueError("expected a full Foundation commit")
    old = manifest.read(previous)
    with tempfile.TemporaryDirectory() as tmp:
        kit = archive.unpack(path, Path(tmp), checksum)
        observed = archive.inspect_package(kit, commit)
    observed["archive_sha256"] = checksum
    return {"status": "needs-review", "compared_with": previous, "observed": observed,
            "changed": sorted(k for k, v in observed.items() if old[k] != v),
            "requires_independent_review": sorted(set(old) - set(observed))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--previous", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    args = parser.parse_args()
    print(json.dumps(inspect(args.archive, args.sha256, args.commit, args.previous), indent=2, sort_keys=True))
