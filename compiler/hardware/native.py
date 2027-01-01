# SPDX-License-Identifier: Apache-2.0
"""Run fixed, reviewed Rattle bodies assembled into a Mac test executable."""
from pathlib import Path
import platform
import random
import struct
import subprocess

from reader.macho import branch_target, checked_words, text_segment

_HERE = Path(__file__).resolve().parent

# Pinned from the signed distance-demo's __text at 0x10000c784.
# A compiler change requires a fresh review before executing its instructions.
_REVIEWED = (
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x17fffec7,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3, 0xa93ddbb5,
    0xaa0003f3, 0xaa0103f4, 0xeb01001f, 0x540000a2,
    0xaa1303e1, 0xcb130280, 0xaa0003f5, 0x14000004,
    0xaa1403e1, 0xcb140260, 0xaa0003f5, 0xaa1503e0,
    0xa97ed3b3, 0xa97ddbb5, 0x910003bf, 0xa8c17bfd, 0xd65f03c0,
)


_CHOICE = _REVIEWED[:8] + _REVIEWED[9:12] + (0x54000062,)
_RESTORE = (0xa97ed3b3,) + _REVIEWED[-3:]
_FUNCTIONS = {
    "distance": (_REVIEWED, lambda a, b: abs(a - b)),
    "minimum": (_CHOICE + (0xaa1303e9, 0x14000003, 0xaa1403e9, 0xaa1403f3, 0xaa1303e0)
                + _RESTORE, min),
    "maximum": (_CHOICE + (0xaa1403e9, 0x14000003, 0xaa1303e9, 0xaa1303f4, 0xaa1403e0)
                + _RESTORE, max),
}


def _pairs():
    # Include both orders, equality, carries across each bit and wrap at 2**64.
    mask = (1 << 64) - 1
    edges = sorted({((1 << bit) + delta) & mask
                    for bit in range(65) for delta in (-1, 0, 1)})
    for a in edges:
        for b in edges:
            yield a, b
    # The remaining main input pairs are already in the edge grid.
    yield from ((19, 61), (61, 19), (19, 19))
    rng = random.Random(0xA64)
    for _ in range(65536):
        yield rng.getrandbits(64), rng.getrandbits(64)
    for _ in range(512):
        a = rng.getrandbits(64)
        yield a, a
        yield a, (a + 1) & mask
        yield (a + 1) & mask, a


def exercise(work: Path, words: list[int], required=(), *, function="distance") -> int:
    """Build in an empty private directory and check every full-width result."""
    body = tuple(words)
    reviewed, expected = _FUNCTIONS[function]
    if any(type(w) is not int for w in body) or body != reviewed:
        raise ValueError(f"refusing to execute unreviewed {function} instructions")
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise RuntimeError(f"native {function} checks require Apple silicon")
    work = work.resolve(strict=True)
    if any(work.iterdir()):
        raise ValueError("expected an empty private build directory")
    with (work / "words.inc").open("x") as out:
        for word in body:
            out.write(f"    .long 0x{word:08x}\n")

    exe = work / f"check-{function}"
    subprocess.run(["/usr/bin/cc", "-arch", "arm64", "-O2", "-Wall", "-Wextra", "-Werror",
                    f'-DFUNCTION_NAME="{function}"', _HERE / "check.c", _HERE / "call.S", "-I", work, "-o", exe],
                   check=True, timeout=60)
    symbols = subprocess.check_output(["/usr/bin/nm", "-n", exe], text=True, timeout=20)

    def address(name):
        matches = [int(row[0], 16) for line in symbols.splitlines()
                   if (row := line.split())[1:] == ["T", name]]
        if len(matches) != 1:
            raise ValueError(f"expected one linked {name} symbol")
        return matches[0]

    base, text = text_segment(exe)
    pc = address("_distance_body")
    checked_words(base, text, pc, list(body))
    # The only outgoing B is at pc+12, originally targeting the runtime's
    # stack-overflow handler at pc-1240. Our guarded harness traps there.
    checked_words(base, text, pc - 1240, [0xd4200000])

    wrapper = address("_call_distance")
    if not base <= wrapper < pc - 1240:
        raise ValueError("invalid linked wrapper address")
    calls = []
    for addr in range(wrapper, pc - 1240, 4):
        word, = struct.unpack_from("<I", text, addr - base)
        if word >> 26 == 0b100101:
            calls.append(branch_target(addr, word))
    if calls != [pc]:
        raise ValueError(f"wrapper must call the exact {function} body once")

    missing = set(required)
    data = bytearray()
    for a, b in _pairs():
        missing.discard((a, b))
        data.extend(struct.pack("<QQQ", a, b, expected(a, b)))
    if missing:
        raise ValueError(f"unexercised main inputs {sorted(missing)}")
    count = len(data) // 24
    output = subprocess.check_output([exe], input=data, timeout=30)
    if not count or output != f"{count}\n".encode():
        raise ValueError("native check did not process all input triples")
    return count
