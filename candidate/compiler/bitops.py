# SPDX-License-Identifier: Apache-2.0
"""Bind the two bitwise proofs to the BL targets of actual compiler images."""
from pathlib import Path
import re
import struct
import subprocess

from build_cases import BASE, HERE, digest, require
from reader.macho import branch_target, checked_words, text_segment

CASES = (("xor_words", "xorWords", 42), ("and_words", "andWords", 1))


def verify(tool: Path, work: Path, spec):
    pins = (HERE / "Compiled/Bitwise.lean").read_text()
    result = {}
    for name, table, expected in CASES:
        mir, exe = work / (name + ".mir"), work / name
        args = ["--crate-name", name, "--output"]
        subprocess.run([tool, "mir", *args, mir, HERE / "fixture" / (name + ".rt")],
                       cwd=work, check=True, timeout=35)
        subprocess.run([tool, "arm64-link", "--unproved", "--target", "arm64-macos",
                        *args, exe, mir], cwd=work, check=True, timeout=35)
        stamp = digest(exe)
        require(stamp == spec[name], "changed bitwise image")
        base, text = text_segment(exe)
        require(base == BASE and len(text) >= 96, "unexpected entry")
        main = struct.unpack_from("<24I", text)
        require(main.index(0xd65f03c0) == 23 and
                [i for i, w in enumerate(main) if w >> 26 == 0b100101] == [10], "unexpected caller")
        target = branch_target(base + 40, main[10])
        require(target == 0x10000c7cc, "unexpected callee")
        match = re.search(rf"^def {table} : Array \(BitVec 32\) := #\[([^]]+)\]$", pins, re.M)
        require(match, "missing bitwise instruction pin")
        words = [int(word.strip(), 16) for word in match[1].split(",")]
        require(len(words) == 13 and words[-1] == 0xd65f03c0, "wrong length or return")
        checked_words(base, text, target, words)
        require(stamp == digest(exe), "changed image")
        completed = subprocess.run([exe], cwd=work, capture_output=True, timeout=10)
        require((completed.returncode, completed.stdout, completed.stderr) == (expected, b"", b""),
                "unexpected bitwise result")
        result[name] = dict(sha256=stamp, callee_pc=hex(target), words=len(words), status=expected)
    return result
