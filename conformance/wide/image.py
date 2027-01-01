# SPDX-License-Identifier: Apache-2.0
"""Read two Darwin write stubs from each reviewed Foundation compiler as data."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
COMPILERS = json.loads((HERE / "compilers.json").read_text(encoding="ascii"))
# The full stub also contains two linker-selected GOT addresses. Only the
# last 268 bytes enter the proof. The native experiment uses 256 of those.
STUB = {
    1103: "77ba2eb2a8ccff3588cce51d183f22c4d0513f2e4de724fa8faa332e2eb16883",
    134: "8f4a2137c8f4c311837d3eb80be2341893bfe6a050ba574bf34bebcb2912f734",
}
SUFFIX = {
    1103: "93dd048f65f4cc1004149e96d2d61c76dd5587e5f01cfc36f3dbae4995686ec5",
    134: "13b5d5a4350dc1c301e601da7fad71e2fb6ccbfc8c427c3969e169438320dd10",
}

# Measured words from 63f25520d at file offset 0xb5438 + 72. Words 5
# through 58 inclusive are data. The earlier tail differs at bytes 178..179.
LINKED = (
    0xb9400000, 0xf101ac1f, 0x540007a8, 0x10000049, 0x14000037, 0x00010000,
    0x00030002, 0x00050004, 0x00070006, 0x00090008, 0x0023000a, 0x000d000c,
    0x000f000e, 0x00110010, 0x00130012, 0x00150014, 0x00170016, 0x00190018,
    0x001b001a, 0x001d001c, 0x001f001e, 0x00210020, 0x000b0022, 0x00720073,
    0x00590058, 0x005b005a, 0x005d005c, 0x005f005e, 0x00610060, 0x00630062,
    0x00650064, 0x00670066, 0x00690068, 0x006b006a, 0x006d006c, 0x006f006e,
    0x00240028, 0x00710070, 0x04430027, 0x007a0057, 0x00420074, 0x04490448,
    0x044b044a, 0x0025044c, 0x00860026, 0x04510450, 0x04530452, 0x0455004b,
    0x04570456, 0x007d0458, 0x002a002b, 0x045d0054, 0x0048004a, 0x0043003d,
    0x003c003f, 0x003e0047, 0x0467005f, 0x00820083, 0x046b046a, 0x8b000129,
    0x8b000129, 0x79400120, 0x14000002, 0x91100000, 0xcb0003e0, 0xa8c17bfd,
    0xd65f03c0,
)

# Separate source for the semantics: tools/library/test_darwin_numbers.py.
# Entry 79 changed from 1024 + EFTYPE to 134. No other row changed.
REFERENCE = (
       0,    1,    2,    3,    4,    5,    6,    7,    8,    9,   10,  35,
      12,   13,   14,   15,   16,   17,   18,   19,   20,   21,   22,  23,
      24,   25,   26,   27,   28,   29,   30,   31,   32,   33,   34,  11,
     115,  114,   88,   89,   90,   91,   92,   93,   94,   95,   96,  97,
      98,   99,  100,  101,  102,  103,  104,  105,  106,  107,  108, 109,
     110,  111,   40,   36,  112,  113,   39, 1091,   87,  122,  116,  66,
    1096, 1097, 1098, 1099, 1100,   37,   38,  134, 1104, 1105, 1106, 1107,
      75, 1109, 1110, 1111, 1112,  125,   43,   42,   84, 1117,   74,  72,
      61,   67,   63,   60,   71,   62,   95, 1127,  131,  130, 1130, 1131,
)


def reference(eftype):
    if eftype not in SUFFIX:
        raise ValueError("unreviewed EFTYPE mapping")
    return REFERENCE[:79] + (eftype,) + REFERENCE[80:]


def suffix(eftype):
    """Reconstruct the measured bytes offline and enforce the original digest."""
    data = struct.pack("<67I", *LINKED)
    if eftype == 1103:
        data = data[:178] + b"\x4f\x04" + data[180:]
    if eftype not in SUFFIX:
        raise ValueError("unreviewed EFTYPE mapping")
    if sha256(data).hexdigest() != SUFFIX[eftype]:
        raise ValueError("suffix differs from linked compiler bytes")
    if struct.unpack_from("<108H", data, 20) != reference(eftype):
        raise ValueError("linked table differs from the reference")
    return data


def check_compiler(data):
    digest = sha256(data).hexdigest()
    pins = [p for p in COMPILERS if p["compiler"] == digest]
    if len(pins) != 1:
        raise ValueError("expected exactly one reviewed compiler matching SHA-256 " + digest)
    pin = pins[0]
    eftype = pin["eftype"]
    offsets = [int(x, 16) for x in pin["offsets"]]
    if (sorted((x + 92) % 8 for x in offsets) != [0, 4]
            or offsets[0] < 0 or offsets[0] + 340 > offsets[1]):
        raise ValueError("expected two distinct stubs with both table alignments")
    for offset in offsets:
        stub = data[offset:offset + 340]
        if sha256(stub).hexdigest() != STUB[eftype] or stub[72:] != suffix(eftype):
            raise ValueError(f"unexpected write stub at file offset {offset:#x}")
    return pin


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, nargs="+")
    try:
        results = [check_compiler(p.read_bytes()) for p in parser.parse_args().compiler]
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(results, indent=2))
