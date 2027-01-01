#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check a reassembled Darwin errno lookup on native Apple silicon."""
import json
import platform
import struct
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from image import BODY, REFERENCE, images
sys.path.insert(0, str(HERE.parent))
from darwin_probe import MASK, SENTINEL, comparison_flags, inputs, read_body, run

FAULTS = {"clean": [], "signed": [104, 105], "early": [107], "entry60": [60]}


def expected(x, variant="clean"):
    """X0, NZCV from CMP X0, #107, then table-relative X9 or its entry value."""
    flags = comparison_flags(x)
    if x > 107 or (variant == "early" and x == 107):
        return -x & MASK, flags, SENTINEL
    byte = REFERENCE[x]
    if variant == "signed" and byte >= 128:
        byte -= 256
    if variant == "entry60" and x == 60:
        byte ^= 1
    return -byte & MASK, flags, x


def discrepancies(values, output, variant="clean"):
    if len(output) != 24 * len(values):
        raise ValueError("wrong capture length")
    rows = struct.iter_unpack("<QQQ", output)
    return [x for x, row in zip(values, rows) if row != expected(x, variant)]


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
        f"-DSIGNED={int(variant == 'signed')}", HERE / "lookup.S", HERE / "capture.c", "-o", binary)
    run("/usr/bin/codesign", "--verify", "--strict", binary)
    found, body = read_body(binary, len(BODY))
    if found != alignment or body != expected_body(variant):
        raise ValueError(f"unexpected {variant} image for alignment {alignment}")
    output = run(binary, data=b"".join(struct.pack("<Q", x) for x in values))
    changed = discrepancies(values, output)
    if changed != FAULTS[variant]:
        raise ValueError(f"{variant} changed {len(changed)} inputs, first ten {changed[:10]}")
    if variant != "clean":
        wrong = discrepancies(values, output, variant)
        if wrong:
            raise ValueError(f"{variant} produced the wrong result, flags or X9 at input {wrong[0]}")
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
