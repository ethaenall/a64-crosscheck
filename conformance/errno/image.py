# SPDX-License-Identifier: Apache-2.0
"""Two lookup sites in the Foundation 15c09945 Apple Silicon compiler."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct

COMPILER = "822e70f415670869ebb4daf41db0ca5a9a8b8ff0455d003bb1dd102dc7c777f1"
STUB = "77045d95de8c58db85c545702893dd84d4bf6913ce1ef0a0f04c38b3e28b66e4"
SLICE = "df05b0d1fdb34cfbbff390bd35ce4ba561ff3012af52ec845b40505e3689e34c"
FIRST = (0x1000b4700, 0x1000f9f6c)

# Seven instructions with 27 inline words of data, in linked order.
WORDS = (
    0xf101ac1f, 0x54000408, 0x10000049, 0x1400001c,
    0x03020100, 0x07060504, 0x230a0908, 0x0f0e0d0c,
    0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
    0x0b222120, 0x59587273, 0x5d5c5b5a, 0x61605f5e,
    0x65646362, 0x69686766, 0x6d6c6b6a, 0x24286f6e,
    0x0b277170, 0x42747a57, 0x47474747, 0x16262547,
    0x05050d0d, 0x0808084b, 0x2a2b7d08, 0x484a3d54,
    0x3c3f433d, 0x265f3e47, 0x01698283, 0x8b000129,
    0x39400120, 0xcb0003e0,
)
BODY = struct.pack("<34I", *WORDS)

# The byte oracle comes separately from Foundation's map_errno.py. See README.
REFERENCE = bytes([
      0,   1,   2,   3,   4,   5,   6,   7,   8,   9,  10,  35,
     12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,
     24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  11,
    115, 114,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,
     98,  99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
    110, 111,  40,  36, 112, 113,  39,  11,  87, 122, 116,  66,
     71,  71,  71,  71,  71,  37,  38,  22,  13,  13,   5,   5,
     75,   8,   8,   8,   8, 125,  43,  42,  84,  61,  74,  72,
     61,  67,  63,  60,  71,  62,  95,  38, 131, 130, 105,   1,
])


def images():
    """Use the actual neighboring instruction when a table edge splits a word."""
    if sha256(BODY).hexdigest() != SLICE or BODY[16:124] != REFERENCE:
        raise ValueError("lookup differs from the pinned slice or byte oracle")
    sites = []
    for first in FIRST:
        table = first + 16
        aligned = range(table & ~7, (table + len(REFERENCE) + 7) & ~7, 8)
        sites.append(dict(
            label="compiler", image=COMPILER, entry=first - 76, first=first,
            end=first + len(BODY), table=table, count=55, stub=STUB,
            oracle=sha256(REFERENCE).hexdigest(), expected=list(REFERENCE),
            code={first + i * 4: WORDS[i] for i in (0, 1, 2, 3, 31, 32, 33)},
            memory={a: struct.unpack_from("<Q", BODY, a - first)[0] for a in aligned},
        ))
    return sites


def check_compiler(data):
    """Verify a saved compiler as data. These offsets apply only to this digest."""
    if sha256(data).hexdigest() != COMPILER:
        raise ValueError("expected the 15c09945 compiler, SHA-256 " + COMPILER)
    # __TEXT,__text has address 0x100090000 and file offset 0x90000.
    for site in images():
        offset = site["entry"] - 0x100000000
        stub = data[offset:offset + 4 * site["count"]]
        if sha256(stub).hexdigest() != STUB or stub[76:-8] != BODY:
            raise ValueError(f"unexpected write stub at {site['entry']:#x}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    try:
        check_compiler(parser.parse_args().compiler.read_bytes())
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print("Matched both 55-word stubs and both 136-byte lookups.")
