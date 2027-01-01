#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the 256-byte lookup with a separate errno reference on Apple silicon."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from darwin_probe import MASK, SENTINEL, comparison_flags, inputs, read_body, run
from image import COMPILERS, SUFFIX, reference, suffix

VARIANTS = ("clean", "early", "narrow", "stale", "offset")


def expected(x, table):
    if x <= 107:
        return -table[x] & MASK, comparison_flags(x), 2 * x
    return -(x + 1024) & MASK, comparison_flags(x), SENTINEL


def expected_body(eftype, variant):
    """Only execute a locally assembled probe if its exact bytes were reviewed."""
    body = bytearray(suffix(eftype)[4:-8])
    if variant == "early":
        struct.pack_into("<I", body, 4, 0x540007a2)  # B.HS, also bypassing 107
    elif variant == "narrow":
        struct.pack_into("<I", body, 240, 0x39400120)  # LDRB in place of LDRH
    elif variant == "stale":
        struct.pack_into("<H", body, 16 + 2 * 79, 1103 if eftype == 134 else 134)
    elif variant == "offset":
        struct.pack_into("<I", body, 248, 0x91100400)  # ADD X0, X0, #1025
    elif variant != "clean":
        raise ValueError("unknown variant")
    return bytes(body)


def check_rows(values, data, table, variant):
    """Check every field, including exact wrong outputs in the four controls."""
    if len(data) != len(values) * 24:
        raise ValueError("wrong capture length")
    if variant not in VARIANTS:
        raise ValueError("unknown variant")
    mismatches = dict(x0=0, nzcv=0, x9=0)
    for x, got in zip(values, struct.iter_unpack("<3Q", data)):
        expected_row = expected(x, table)
        x0, flags, x9 = expected_row
        if variant == "early" and x == 107:
            x0, x9 = -(x + 1024) & MASK, SENTINEL
        if variant == "narrow" and x <= 107:
            x0 = -(table[x] & 255) & MASK
        if variant == "stale" and x == 79:
            x0 = -(1103 if table[79] == 134 else 134) & MASK
        if variant == "offset" and x > 107:
            x0 = -(x + 1025) & MASK
        if got != (x0, flags, x9):
            raise ValueError(f"{variant} input {x}: observed {got}, wanted {(x0, flags, x9)}")
        for name, before, after in zip(mismatches, expected_row, got):
            mismatches[name] += int(before != after)
    if variant != "clean" and not any(mismatches.values()):
        raise ValueError(f"control {variant} made no observable difference")
    return mismatches


def capture(work, eftype, alignment, variant, values):
    table = reference(eftype)
    assembled = list(table)
    if variant == "stale":
        assembled[79] = 1103 if eftype == 134 else 134
    (work / "table.inc").write_text(".short " + ",".join(map(str, assembled)) + "\n", encoding="ascii")
    binary = work / f"probe-{eftype}-{alignment}-{variant}"
    run("/usr/bin/cc", "-Wall", "-Wextra", "-Werror", "-O2", "-I", work,
        f"-DSHIFT={alignment // 4}", f"-DEARLY={int(variant == 'early')}",
        f"-DNARROW={int(variant == 'narrow')}", f"-DOFFSET={int(variant == 'offset')}",
        HERE / "lookup.S", HERE.parent / "errno/capture.c", "-o", binary)
    run("/usr/bin/codesign", "--verify", "--strict", binary)
    found, body = read_body(binary, 256)
    if found != alignment or body != expected_body(eftype, variant):
        raise ValueError(f"unexpected {variant} image for alignment {alignment}")
    data = run(binary, data=b"".join(struct.pack("<Q", x) for x in values))
    return record(eftype, alignment, variant, values, body, data)


def record(eftype, alignment, variant, values, body, data):
    mismatches = check_rows(values, data, reference(eftype), variant)
    return dict(eftype=eftype, alignment=alignment, variant=variant, cases=len(values),
                differing_fields=mismatches, image_sha256=sha256(body).hexdigest(),
                rows_sha256=sha256(data).hexdigest(),
                at_107=list(struct.unpack_from("<3Q", data, 24 * values.index(107))))


def compare_reports(actual, path):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate report field")
        return result

    saved = json.loads(path.read_text(encoding="ascii"), object_pairs_hook=unique)
    # Compare types as well as values. In Python, True == 1 and 0.0 == 0.
    if json.dumps(saved, sort_keys=True) != json.dumps(actual, sort_keys=True):
        raise ValueError(f"observations differ from {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="require a match with a saved report")
    args = parser.parse_args()
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise SystemExit("Run with native arm64 Python on macOS.")
    values = inputs()
    observations = []
    with tempfile.TemporaryDirectory() as tmp:
        for eftype in SUFFIX:
            alignments = {(int(x, 16) + 92) % 8 for pin in COMPILERS
                          if pin["eftype"] == eftype for x in pin["offsets"]}
            if alignments != {0, 4}:
                raise ValueError("expected both alignments")
            for alignment in sorted(alignments):
                for variant in VARIANTS:
                    observations.append(capture(Path(tmp), eftype, alignment, variant, values))
    if args.compare:
        compare_reports(observations, args.compare)
    print(json.dumps(observations, indent=2))


if __name__ == "__main__":
    main()
