# SPDX-License-Identifier: Apache-2.0
"""Measure BL +16 with all NZCV inputs and a callee that deliberately clears Z."""

import json
import os
import platform
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROW = struct.Struct("<7Q")
WORD = 0x94000004


def observations(result, clear_z):
    """Validate every raw field before projecting NZCV to its four bits."""
    if result.stderr or len(result.stdout) != 16 * ROW.size:
        raise ValueError("expected 16 complete BL records and empty stderr")
    rows = []
    for flags, (echo, before, entry, returned, link, target, word) in enumerate(
            ROW.iter_unpack(result.stdout)):
        if echo != flags:
            raise ValueError(f"missing or out-of-order BL input {flags:x}")
        if (link, target, word) != (4, 16, WORD):
            raise ValueError(f"wrong BL encoding or displacement for input {flags:x}")
        after = flags & ~4 if clear_z else flags
        if (before, entry, returned) != (flags << 28, flags << 28, after << 28):
            raise ValueError(f"unexpected NZCV for input {flags:x} (clear_z={clear_z})")
        rows.append(dict(input=echo, before=before >> 28, entry=entry >> 28,
                         returned=returned >> 28))
    # Both builds use the same C check for preservation. Only the control
    # must report a mismatch, and it must have produced all the right rows.
    if result.returncode != int(clear_z):
        raise ValueError(f"unexpected BL driver exit {result.returncode} (clear_z={clear_z})")
    return rows


def capture(directory, clear_z):
    cc = os.environ.get("CC") or ("/usr/bin/cc" if sys.platform == "darwin" else "cc")
    exe = directory / ("clear-z" if clear_z else "preserve")
    args = [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    if clear_z:
        args.append("-DCLEAR_Z_BEFORE_RETURN")
    subprocess.run([*args, HERE / "driver.c", HERE / "probe.S", "-o", exe],
                   cwd=directory, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                   stderr=subprocess.PIPE, check=True, timeout=90)
    result = subprocess.run([exe], cwd=directory, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=15)
    return observations(result, clear_z)


def run():
    if (sys.platform not in {"darwin", "linux"} or sys.byteorder != "little"
            or platform.machine().lower() not in {"arm64", "aarch64"}):
        raise ValueError("BL capture requires little-endian ARM64 macOS or Linux")
    with tempfile.TemporaryDirectory(prefix="a64-bl-") as tmp:
        preserved = capture(Path(tmp), False)
        control = capture(Path(tmp), True)
    changed = [r["input"] for r in control if r["returned"] != r["entry"]]
    if changed != [4, 5, 6, 7, 12, 13, 14, 15]:
        raise ValueError("BL control did not change exactly the eight Z-set inputs")
    return dict(schema=1, word=f"{WORD:08x}", target_delta=16, link_delta=4,
                preserved=preserved, clear_z=control, changed_inputs=changed)


if __name__ == "__main__":
    try:
        print(json.dumps(run(), sort_keys=True))
    except ValueError as exc:
        sys.exit(str(exc))
    except (OSError, subprocess.SubprocessError):
        sys.exit("could not build or run the BL probe with the native C compiler")
