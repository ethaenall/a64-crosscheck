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


def branch_limits(repo: Path, work: Path) -> None:
    """Reproduce the first forward imm19 overflow at the pinned buf.rt patch sites."""
    src = repo / "rattle/compiler/backend/arm64/src"
    patch = (src / "buf.rt").read_text(encoding="utf-8")
    for expr in ("cbz(rt, delta_words)", "cbnz(rt, delta_words)", "b_cond(c, delta_words)"):
        if f"=> {expr}," not in patch:
            raise ValueError(f"review changed label patch {expr}")
    # Nonnegative inputs also work in the original strict interpreter. Keep
    # the expected words independent of the lifted Lean expressions.
    test = """mod arm64;
use arm64::*;
fn main() -> u8 {
    let delta_words = (262144i64).wrapping_sub(0);
    if cbz(9, 262143) != 0xb47fffe9 { return 1; }
    if cbnz(9, 262143) != 0xb57fffe9 { return 2; }
    if b_cond(Cond::Eq, 262143) != 0x547fffe0 { return 3; }
    if cbz(9, delta_words) != 0xb4800009 { return 4; }
    if cbnz(9, delta_words) != 0xb5800009 { return 5; }
    if b_cond(Cond::Eq, delta_words) != 0x54800000 { return 6; }
    97
}
"""
    source = (src / "arm64.rt").read_text(encoding="utf-8")
    result = _interpret(repo, work, source, test)
    if result != "returned 97":
        raise ValueError(f"unexpected imm19 boundary behavior: {result}")
    print("REPRODUCED CBZ, CBNZ and B.cond wrap from +262144 to -262144 words", flush=True)


def _stack_cases():
    for i, width in enumerate(("B8", "B16", "B32", "B64")):
        size = 1 << i
        for frame, base, off in (
            (512, "FP", -264), (512, "FP", -257), (512, "FP", -256),
            (512, "X9", -264), (0, "FP", -264), (512, "FP", -512),
            (512, "FP", -513), (512, "FP", -(1 << 63) + 1),
            (4096*size + 272, "FP", -272 - size),
            (4096*size + 272, "FP", -272),
            (4096*size + 272, "FP", -273),
        ):
            slot, remainder = divmod(frame + off, size)
            valid = (frame and base == "FP" and off < -256 and not remainder and 0 <= slot < 4096)
            yield width, frame, base, off, slot if valid else None


def stack_offsets(repo: Path, work: Path) -> None:
    """Keep the original method body and only the CodeBuf field it reads."""
    src = repo / "rattle/compiler/backend/arm64/src"
    text = (src / "buf.rt").read_text(encoding="utf-8")
    method = text[text.index("    fn stack_offset"):].split("\n    }", 1)[0] + "\n    }"
    if method.count("self.frame.wrapping_add(off as u64)") != 1:
        raise ValueError("review changed SP-relative stack offset")
    module = (src / "arm64.rt").read_text(encoding="utf-8")
    header = """mod arm64;
use arm64::*;
#[derive(Drop)]
struct CodeBuf { frame: u64 }
impl CodeBuf {
"""
    body = ["}", "fn main() -> u8 {"]
    for i, (width, frame, base, off, want) in enumerate(_stack_cases(), 1):
        some = "false" if want is None else f"n == {want}"
        none = "true" if want is None else "false"
        body.append(f"""    let b{i} = CodeBuf {{ frame: {frame} }};
    let ok{i} = match b{i}.stack_offset(Width::{width}, {base}, {off}) {{
        Some(n) => {some}, None => {none},
    }};
    if !ok{i} {{ return {i}; }}""")
    body.append("    97\n}\n")
    fixture = header + method + "\n" + "\n".join(body)
    work.mkdir()
    fault = _interpret(repo, work / "original", module, fixture)
    if not (fault.startswith("faulted: LossyCast\n") and "in enc::impl-CodeBuf::stack_offset " in fault):
        raise ValueError(f"missing deep frame cast fault: {fault}")
    fixed = fixture.replace("off as u64", "off.cast_unsigned()")
    result = _interpret(repo, work / "reinterpreted", module, fixed)
    if result != "returned 97":
        raise ValueError(f"unexpected stack_offset result: {result}")
    print(f"REPRODUCED stack_offset LossyCast, {i} cases passed with cast_unsigned", flush=True)
