# SPDX-License-Identifier: Apache-2.0
"""Exercise Rattle's unchanged load_imm method under strict MIR.

Only CodeBuf's storage and emit method are replaced. The original arm64.rt
supplies the instruction encoders. This checks the exact sequence of words,
including length and order, rather than executing the resulting instructions.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import re

from oracle.native import _interpret

_METHOD_SHA256 = "a6f81dcc013f362f7a4840b463872b01f667927b487f2dcf393adcbc8ad57283"
_SUCCESS = 253
_BUFFER = """// Includes load_imm from Rattle, copyright 2026 Anthropic PBC.
// SPDX-License-Identifier: Apache-2.0
mod arm64;
use arm64::*;

#[derive(Drop)]
struct CodeBuf {
    count: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl CodeBuf {
    fn emit(&mut self, word: u32) {
        if self.count == 0 { self.a = word; }
        if self.count == 1 { self.b = word; }
        if self.count == 2 { self.c = word; }
        if self.count == 3 { self.d = word; }
        self.count = self.count + 1;
    }

"""
_CHECK = """}

fn check(rd: u32, val: u64, n: u32, a: u32, b: u32, c: u32, d: u32) -> bool {
    let mut buf = CodeBuf { count: 0, a: 0, b: 0, c: 0, d: 0 };
    buf.load_imm(rd, val);
    buf.count == n && buf.a == a && buf.b == b && buf.c == c && buf.d == d
}
"""


def _extract(source: str) -> str:
    methods = re.findall(r"^    pub fn load_imm\(.*?^    \}\n", source, re.M | re.S)
    if len(methods) != 1 or hashlib.sha256(methods[0].encode()).hexdigest() != _METHOD_SHA256:
        raise ValueError("review changed or missing CodeBuf::load_imm before running strict MIR")
    return methods[0]


def _values():
    # Enumerate every subset of occupied halfwords. Distinct lane patterns
    # detect swaps. The all-ones pattern includes the MOVN special case.
    yield from (0, 1 << 63, 0x3FF0000000000000, 0x123456789ABCDEF0)
    for lanes in ((1, 2, 4, 8), (0xFFFF,) * 4, (0x7FFF, 0x8000, 0x8001, 0xFFFE),
                  (0x1357, 0x2468, 0xABCD, 0xFEDC)):
        for occupied in range(1, 16):
            yield sum(h << (16 * i) for i, h in enumerate(lanes) if occupied & (1 << i))


def _expected(rd: int, val: int) -> list[int]:
    # Move-wide encoding: sf=1, opc=00/10/11 (N/Z/K), 100101, hw, imm16, Rd.
    if val == 2**64 - 1:
        return [(0b100100101 << 23) | rd]
    lanes = [(i, h) for i in range(4) if (h := (val >> (16 * i)) & 0xFFFF)]
    return [((0b110100101 if j == 0 else 0b111100101) << 23) | (i << 21) | (h << 5) | rd
            for j, (i, h) in enumerate(lanes or [(0, 0)])]


def _program(method, cases, wrong=False):
    body = [_BUFFER + method + _CHECK]
    for rd, group in enumerate(cases):
        body.append(f"fn group_{rd}() -> bool {{")
        for index, (value, expected) in enumerate(group):
            words = expected + [0] * (4 - len(expected))
            if wrong and rd == len(cases) - 1 and index == len(group) - 1:
                words[len(expected) - 1] ^= 1
            args = ", ".join(map(str, [rd, value, len(expected), *words]))
            body.append(f"    if !check({args}) {{ return false; }}")
        body.append("    true\n}")
    body.append("fn main() -> u8 {")
    for rd in range(len(cases)):
        body.append(f"    if !group_{rd}() {{ return {rd + 1}; }}")
    body.append(f"    {_SUCCESS}\n}}\n")
    return "\n".join(body)


def verify(repo: Path, work: Path) -> None:
    src = repo.resolve() / "rattle/compiler/backend/arm64/src"
    method = _extract((src / "buf.rt").read_bytes().decode("utf-8"))
    module = (src / "arm64.rt").read_bytes().decode("utf-8")
    values = list(_values())
    if len(values) != 64 or len(set(values)) != len(values):
        raise ValueError("missing or duplicate load_imm cases")
    cases = [[(val, _expected(rd, val)) for val in values] for rd in range(32)]
    work.mkdir(parents=True, exist_ok=True)
    for wrong, name, result in ((False, "load-imm", _SUCCESS), (True, "load-imm-wrong", 32)):
        outcome = _interpret(repo.resolve(), work / name, module, _program(method, cases, wrong))
        if outcome != f"returned {result}":
            raise ValueError(f"strict MIR {name} expected {result}, got {outcome}")
    print(f"PASS strict MIR load_imm: {len(cases) * len(values)} sequences, "
          "all 16 occupancy patterns and 32 destination codes, rejected changed last word",
          flush=True)
