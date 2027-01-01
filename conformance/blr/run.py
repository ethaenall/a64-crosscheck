# SPDX-License-Identifier: Apache-2.0
"""Check two BLR images and Saad Fikri's BL .+4 control on matching inputs."""

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = ("blr16", "blr30", "skip")
SEED = 1553
MASK = (1 << 64) - 1
HEADER = struct.Struct("<2Q27I")  # first image, outer return site, three linked images
ROW = struct.Struct("<14Q")       # two six-register snapshots and the two X16 samples
FIELDS = ("initial X0", "initial X1", "initial NZCV", "initial SP", "initial FP",
          "return site", "X0", "X1", "NZCV", "SP", "FP", "LR", "initial X16", "X16")


def expected_words(name):
    """Independent of the assembler. ADR at +8 targets the leaf at +28."""
    adr, call = {
        "blr16": (0x100000B0, 0xD63F0200),
        "blr30": (0x100000BE, 0xD63F03C0),
        "skip": (0x100000BE, 0x94000001),
    }[name]
    return (0xA9BF7BFD, 0x910003FD, adr, call, 0x8B010000, 0xA8C17BFD,
            0xD65F03C0, 0x8B1E0000, 0xD65F03C0)


def inputs(count):
    if not 1 <= count <= 65536:
        raise ValueError("count must be between 1 and 65536")
    # First the regression from rattle-foundation/rattle #1553, then its
    # oracle's edge operands crossed with all NZCV values, then seeded pairs.
    edges = (0, 1, (1 << 63) - 1, 1 << 63, MASK, 0xAAAAAAAAAAAAAAAA)
    cases = [(3, 7, 9), *itertools.product(edges, edges, range(16))]
    rng = random.Random(SEED)
    cases.extend((rng.getrandbits(64), rng.getrandbits(64), i % 16)
                 for i in range(count - len(cases)))
    return cases[:count]


def validate(result, cases):
    """Only return address-free evidence, even when reporting a mismatch."""
    count = len(cases)
    if result.returncode or result.stderr:
        raise ValueError("BLR probe failed or wrote to stderr")
    if not 1 <= count <= 65536 or len(result.stdout) != HEADER.size + 3 * count * ROW.size:
        raise ValueError("expected one header and three complete records per input")
    base, resume, *words = HEADER.unpack_from(result.stdout)
    # Ten observer instructions separate the outer return site and first image.
    if not resume or resume % 4 or base != resume + 40 or base + 108 > 1 << 64:
        raise ValueError("invalid BLR image layout")
    reports = {}
    for i, name in enumerate(NAMES):
        image = words[9 * i:9 * (i + 1)]
        if tuple(image) != expected_words(name):
            raise ValueError(f"{name}: linked words differ")
        reports[name] = dict(verified=count, words=[f"{w:08x}" for w in image])

    records = ROW.iter_unpack(memoryview(result.stdout)[HEADER.size:])
    digest = hashlib.sha256()
    seen = set()
    for index, (x, y, flags) in enumerate(cases):
        if not 0 <= flags < 16:
            raise ValueError(f"case {index}: invalid NZCV input")
        digest.update(f"{x} {y} {flags}\n".encode("ascii"))
        seen.add(flags)
        rows = [next(records) for _ in NAMES]
        # The observer saves X19 and X20 below its frame in every invocation.
        sp = rows[0][3]
        if sp < 16 or sp % 16:
            raise ValueError(f"case {index}: invalid SP")
        preserved = (y, flags << 28, sp, sp + 16, resume)
        for i, (name, row) in enumerate(zip(NAMES, rows)):
            pc = base + i * 36
            link = 0 if name == "skip" else pc + 16
            x16 = pc + 28 if name == "blr16" else 0x1553
            expected = (x, *preserved, (x + y + link) & MASK, *preserved, 0x1553, x16)
            if row != expected:
                field = next(k for k, a, b in zip(FIELDS, row, expected) if a != b)
                raise ValueError(f"{name}, case {index}: wrong {field}")
        if [i for i, (a, b) in enumerate(zip(rows[1], rows[2])) if a != b] != [6]:
            raise ValueError(f"case {index}: control must differ only in X0")

    return dict(schema=1, seed=SEED, cases_per_function=count, input_sha256=digest.hexdigest(),
                nzcv=sorted(seen), by_function=reports, pairs_differing_only_in_x0=count)


def run(count=4096):
    if (sys.platform not in {"linux", "darwin"} or sys.byteorder != "little"
            or platform.machine().lower() not in {"arm64", "aarch64"}):
        raise ValueError("BLR capture requires little-endian ARM64 macOS or Linux")
    cases = inputs(count)
    data = struct.pack("<Q", count) + b"".join(struct.pack("<3Q", *row) for row in cases)
    cc = os.environ.get("CC") or ("/usr/bin/cc" if sys.platform == "darwin" else "cc")
    with tempfile.TemporaryDirectory(prefix="a64-blr-") as tmp:
        exe = Path(tmp) / "probe"
        subprocess.run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        HERE / "driver.c", HERE / "probe.S", "-o", exe],
                       cwd=tmp, stdin=subprocess.DEVNULL, capture_output=True, check=True, timeout=90)
        result = subprocess.run([exe], cwd=tmp, input=data, capture_output=True, timeout=90)
    return validate(result, cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=4096, help="cases per function (1–65536)")
    try:
        print(json.dumps(run(parser.parse_args().count), sort_keys=True))
    except ValueError as exc:
        sys.exit(str(exc))
    except (OSError, subprocess.SubprocessError):
        sys.exit("could not build or run the BLR probe with the native C compiler")
