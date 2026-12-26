#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare signed fixtures from two reviewed Mac archives without executing the outputs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_candidate import archive, b, bitops, manifest


def fixtures(spec):
    source = (b.HERE / "fixture/distance_demo.rt").read_text(encoding="utf-8")
    pins = re.findall(r"^-- (\w+) Mach-O SHA-256 ([a-f0-9]{64})$", manifest.distance_source(spec), re.M)
    b.require([name for name, _ in pins] == [case[0] for case in b.CASES], "unexpected distance cases")
    for (name, x, y, test), (_, stamp) in zip(b.CASES, pins, strict=True):
        status = 42 if abs(x - y) == test else 1
        program = b.replace_once(source, "distance(19, 61) == 42", f"distance({x}, {y}) == {test}")
        program = b.replace_once(program, "result ≡ 42", f"result ≡ {status}")
        yield name, "distance_demo", program, stamp
    for name, _, _ in bitops.CASES:
        yield name, name, (b.HERE / "fixture" / (name + ".rt")).read_text(encoding="utf-8"), spec[name]


def link(compiler, folder, crate, source, stamp):
    folder.mkdir()
    src = folder / (crate + ".rt")
    src.write_text(source, encoding="utf-8")
    mir, exe = folder / "program.mir", folder / "program"
    args = ["--crate-name", crate, "--output"]
    subprocess.run([compiler, "mir", *args, mir, src], cwd=folder, check=True, timeout=45)
    subprocess.run([compiler, "arm64-link", "--unproved", "--target", "arm64-macos", *args, exe, mir],
                   cwd=folder, check=True, timeout=45)
    b.require(b.digest(exe) == stamp, f"unreviewed image for {folder.name}")
    address, text = b.text_segment(exe)
    b.require(b.digest(exe) == stamp, "image changed during inspection")
    return stamp, address, text


def build(work, name, path):
    spec = manifest.read(name)
    work.mkdir()
    kit = archive.unpack(path, work, spec["archive_sha256"])
    identity = archive.inspect_package(kit, spec["commit"])
    manifest.check_identity(dict(identity, archive_sha256=spec["archive_sha256"]), spec)
    return {case: link(kit / "rattle", work / case, crate, source, stamp)
            for case, crate, source, stamp in fixtures(spec)}


def compare(before, after):
    cases = [case[0] for case in (*b.CASES, *bitops.CASES)]
    b.require(set(cases) == before.keys() == after.keys(), "incomplete image set")
    results = {}
    for case in cases:
        first, address, text = before[case]
        last, new_address, new_text = after[case]
        b.require(address == new_address and text and text == new_text, f"changed instruction section: {case}")
        results[case] = dict(before=first, after=last, address=hex(address), bytes=len(text),
                             shared_text_sha256=sha256(text).hexdigest())
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for side in ("before", "after"):
        parser.add_argument(side, choices=sorted(manifest.PINS))
        parser.add_argument(side + "_archive", type=Path)
    args = parser.parse_args()
    b.require(platform.system() == "Darwin" and platform.machine() == "arm64", "native Apple silicon only")
    b.require(not any(key.startswith("DYLD_") for key in os.environ), "remove DYLD overrides")
    b.require(args.before != args.after, "select distinct builds")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        before = build(work / "before", args.before, args.before_archive)
        after = build(work / "after", args.after, args.after_archive)
        print(json.dumps(dict(before=args.before, after=args.after, files=compare(before, after)),
                         indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
