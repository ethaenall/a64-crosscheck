# SPDX-License-Identifier: Apache-2.0
"""Cross-check the MOVN extension on Apple Silicon, independent of the assembler corpus."""
from __future__ import annotations

import re
import struct
import subprocess

# A fixed straight-line program writes every result into one suitably sized array.
# No machine-code input, dynamic assembly loading or self-modifying code.
C_MAIN = """#include <stdint.h>
#include <stdio.h>
static uint64_t results[4 * 65536];
extern void probe(uint64_t *);
int main(void) {
    probe(results);
    return fwrite(results, sizeof results, 1, stdout) == 1 ? 0 : 1;
}
"""


def verify_results(data):
    if len(data) != 4 * 65536 * 8:
        raise ValueError("wrong MOVN result count")
    for index, (word,) in enumerate(struct.iter_unpack("<Q", data)):
        lane, imm = divmod(index, 65536)
        if word != (2**64 - 1) ^ (imm << (16 * lane)):
            raise ValueError(f"MOVN mismatch at lane {lane}, immediate {imm}")


def verify(work):
    from reader.macho import checked_words, text_segment
    work.mkdir()
    (work / "main.c").write_text(C_MAIN, encoding="ascii")
    binary = work / "movn"
    words = []
    with (work / "probe.s").open("w", encoding="ascii") as out:
        out.write(".text\n.p2align 2\n.globl _probe\n_probe:\n")
        for lane in range(4):
            for imm in range(65536):
                out.write(f"movn x9, #{imm}, lsl #{lane * 16}\nstr x9, [x0], #8\n")
                words.extend(((0x125 << 23) | (lane << 21) | (imm << 5) | 9, 0xF8008409))
        out.write("ret\n")
        words.append(0xD65F03C0)
    subprocess.run(["/usr/bin/cc", "-arch", "arm64", "-Wall", "-Wextra", "-Werror",
                    "-O2", "probe.s", "main.c", "-o", binary], cwd=work, check=True, timeout=90)
    base, text = text_segment(binary)
    symbols = subprocess.check_output(["/usr/bin/nm", binary], text=True, timeout=15)
    addr, = re.findall(r"^([0-9a-fA-F]+) T _probe$", symbols, re.M)
    # Check every instruction including stores and final return before running.
    checked_words(base, text, int(addr, 16), words)
    verify_results(subprocess.check_output([binary], cwd=work, timeout=15))
    print("PASS Apple Silicon MOVN X9, all 262,144 immediate/lane pairs", flush=True)
