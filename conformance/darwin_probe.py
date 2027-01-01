# SPDX-License-Identifier: Apache-2.0
"""Domain, flag reference and linked byte checks for Darwin lookup probes."""
import re
import subprocess
from pathlib import Path

MASK = (1 << 64) - 1
SENTINEL = 0x859c11a11ea3b117


def inputs():
    cases = set(range(4096)) | {MASK}
    for k in range(64):
        cases.update(((1 << k) + d) & MASK for d in (-1, 0, 1, 106, 107, 108))
    return sorted(cases)


def comparison_flags(x):
    """NZCV after CMP X0, #107, including signed overflow."""
    delta = (x - 107) & MASK
    negative = delta >> 63
    overflow = bool((x ^ 107) & (x ^ delta) & (1 << 63))
    return (negative << 31) | ((delta == 0) << 30) | ((x >= 107) << 29) | (overflow << 28)


def run(*command, data=b""):
    return subprocess.run(command, cwd=Path(__file__).resolve().parent, input=data, check=True,
                          stdout=subprocess.PIPE, timeout=60).stdout


def read_body(binary, length):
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
    if end - start != length or not base <= start < end <= base + size:
        raise ValueError("invalid lookup extent")
    return start % 8, binary.read_bytes()[offset + start - base:offset + end - base]
