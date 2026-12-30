# SPDX-License-Identifier: Apache-2.0
"""Compare the STLXR operand rule and encoding with Apple's assembler.

Run with python3 -B backend/oracle/stlxr.py. Nothing is linked or executed.
The rejection check expects the Apple clang 21 diagnostic in English.
"""
import itertools
import os
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import assembler
else:
    import assembler


def allowed(status, value, base):
    # WZR and SP encode the same number but name different operands.
    return status != value and (base == 31 or status != base)


def dispatch(project, flavor):
    """Check the complete model dispatch, including fallthrough to later decoders."""
    script = Path(__file__).resolve().with_name("CheckDispatch.lean")
    result = subprocess.check_output(["lake", "env", "lean", "--run", str(script)],
                                     cwd=project, text=True, timeout=180)
    row = "".join("1" if allowed(s, v, b) else "0"
                  for s, v, b in itertools.product(range(32), repeat=3))
    if result != (row + "\n") * 4:
        raise ValueError(f"{flavor} unexpected STLXR dispatch matrix")
    print(f"PASS {flavor} STLXR dispatch for all 131072 operand combinations", flush=True)


def operands(width):
    suffix, reg = [("b", "w"), ("h", "w"), ("", "w"), ("", "x")][width]
    legal, invalid, words = [], [], []
    for status, value, base in itertools.product(range(32), repeat=3):
        rs = "wzr" if status == 31 else f"w{status}"
        rt = reg + ("zr" if value == 31 else str(value))
        rn = "sp" if base == 31 else f"x{base}"
        instruction = f"stlxr{suffix} {rs}, {rt}, [{rn}]"
        if not allowed(status, value, base):
            invalid.append(instruction)
        else:
            legal.append(instruction)
            words.append((width << 30) | 0x0800fc00 | (status << 16) | (base << 5) | value)
    return legal, invalid, words


def verify(width, root):
    legal, invalid, words = operands(width)
    command = ["/usr/bin/cc", "-arch", "arm64", "-Wa,--fatal-warnings", "-ferror-limit=0",
               "-x", "assembler", "-c", "-", "-o"]

    def assemble(rows, target):
        return subprocess.run(command + [target], input="\n".join(rows) + "\n", text=True,
                              env={**os.environ, "LC_ALL": "C"}, cwd=root, timeout=60,
                              capture_output=True)

    good = assemble(legal, "reference.o")
    if good.returncode:
        raise RuntimeError(good.stderr[:600])
    dump = subprocess.check_output(["/usr/bin/otool", "-s", "__TEXT", "__text", "reference.o"],
                                   cwd=root, timeout=30, text=True)
    actual = assembler._words(dump, len(words))
    for instruction, got, want in zip(legal, actual, words):
        if got != want:
            raise ValueError(f"{instruction}: got {got:#x}, expected {want:#x}")
    bad = assemble(invalid, "invalid.o")
    errors = re.findall(r"^<stdin>:(\d+):\d+: error: unpredictable STXR instruction, "
                        r"status is also a source$", bad.stderr, re.M)
    if (bad.returncode != 1 or list(map(int, errors)) != list(range(1, len(invalid) + 1))
            or bad.stderr.count("error:") != len(errors)):
        raise ValueError(f"unexpected diagnostics: {bad.stderr[:600]}")
    print(f"{8 << width} bit: {len(actual)} encodings matched, {len(errors)} expected rejections")
    return len(actual), len(errors)


def main():
    print(subprocess.check_output(["/usr/bin/cc", "--version"], text=True).splitlines()[0])
    with tempfile.TemporaryDirectory() as tmp:
        counts = [verify(width, Path(tmp)) for width in range(4)]
    if counts != [(30783, 1985)] * 4:
        raise ValueError(f"unexpected coverage: {counts}")


if __name__ == "__main__":
    main()
