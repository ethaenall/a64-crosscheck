#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check a reassembled Darwin errno lookup on native Apple silicon."""
import json
import platform
import re
import struct
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from image import BODY, REFERENCE, images

MASK = (1 << 64) - 1
SENTINEL = 0x859c11a11ea3b117
FAULTS = {"clean": [], "signed": [104, 105], "early": [107], "entry60": [60]}


def inputs():
    cases = set(range(4096)) | {MASK}
    for k in range(64):
        cases.update(((1 << k) + d) & MASK for d in (-1, 0, 1, 106, 107, 108))
    return sorted(cases)


def expected(x):
    """X0, NZCV from CMP X0, #107, then table-relative X9 or its entry value."""
    delta = (x - 107) & MASK
    negative = delta >> 63
    overflow = bool((x ^ 107) & (x ^ delta) & (1 << 63))
    flags = (negative << 31) | ((delta == 0) << 30) | ((x >= 107) << 29) | (overflow << 28)
    if x <= 107:
        return -REFERENCE[x] & MASK, flags, x
    return -x & MASK, flags, SENTINEL


def discrepancies(values, output):
    if len(output) != 24 * len(values):
        raise ValueError("wrong capture length")
    rows = struct.iter_unpack("<QQQ", output)
    return [x for x, row in zip(values, rows) if row != expected(x)]


def run(*command, data=b""):
    return subprocess.run(command, cwd=HERE, input=data, check=True,
                          stdout=subprocess.PIPE, timeout=60).stdout


def read_body(binary):
    """Check the bytes between the two assembly labels in __TEXT,__text."""
    labels = dict(re.findall(r"(?m)^([0-9a-fA-F]+) T (_lookup_body|_lookup_end)$",
                             run("/usr/bin/nm", "-n", binary).decode()))
    addresses = {name: int(addr, 16) for addr, name in labels.items()}
    start, end = addresses["_lookup_body"], addresses["_lookup_end"]
    _, section = run("/usr/bin/otool", "-l", binary).decode().split("sectname __text\n")
    if not section.lstrip().startswith("segname __TEXT"):
        raise ValueError("expected __TEXT,__text")
    base, size, offset = (int(re.search(r"\s" + name + r"\s+(\S+)", section)[1], 0)
                          for name in ("addr", "size", "offset"))
    if end - start != len(BODY) or not base <= start < end <= base + size:
        raise ValueError("invalid lookup extent")
    return start % 8, binary.read_bytes()[offset + start - base:offset + end - base]


def expected_body(variant):
    """Check that each fault changes only its intended opcode or table byte."""
    body = bytearray(BODY)
    if variant == "signed":
        struct.pack_into("<I", body, 128, 0x39800120)  # LDRSB X0, [X9]
    elif variant == "early":
        struct.pack_into("<I", body, 4, 0x54000402)  # B.HS to NEG
    elif variant == "entry60":
        body[16 + 60] ^= 1
    elif variant != "clean":
        raise ValueError("unknown variant")
    return bytes(body)


def capture(work, alignment, variant, values):
    table = bytearray(REFERENCE)
    if variant == "entry60":
        table[60] ^= 1
    (work / "table.inc").write_text(".byte " + ",".join(map(str, table)) + "\n", encoding="ascii")
    binary = work / f"probe-{alignment}-{variant}"
    run("/usr/bin/cc", "-Werror", "-Wextra", "-Wall", "-O2", "-I", work,
        f"-DSHIFT={alignment // 4}", f"-DEARLY={int(variant == 'early')}",
        f"-DSIGNED={int(variant == 'signed')}", "lookup.S", "capture.c", "-o", binary)
    run("/usr/bin/codesign", "--verify", "--strict", binary)
    found, body = read_body(binary)
    if found != alignment or body != expected_body(variant):
        raise ValueError(f"unexpected {variant} image for alignment {alignment}")
    output = run(binary, data=b"".join(struct.pack("<Q", x) for x in values))
    changed = discrepancies(values, output)
    if changed != FAULTS[variant]:
        raise ValueError(f"{variant} changed {len(changed)} inputs, first ten {changed[:10]}")
    return dict(alignment=alignment, variant=variant, cases=len(values),
                disagreements=changed, rows_sha256=sha256(output).hexdigest(),
                image_sha256=sha256(body).hexdigest())


def main():
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise SystemExit("Run with native arm64 Python on macOS.")
    alignments = sorted(site["table"] % 8 for site in images())
    if alignments != [0, 4]:
        raise ValueError("expected the two distinct linked alignments")
    values = inputs()
    with tempfile.TemporaryDirectory() as tmp:
        observations = [capture(Path(tmp), a, variant, values)
                        for a in alignments for variant in FAULTS]
    print(json.dumps(observations, indent=2))


if __name__ == "__main__":
    main()
