# SPDX-License-Identifier: Apache-2.0
"""Strict MIR fixtures for direct B and BL fixups in both linkers.

Check the original cast and guard at each site. Reuse those expressions in
minimal fixtures, with a zero return standing for the range error. Both
variants use the corrected mask_signed to isolate the linker's own cast.
This does not invoke a complete linker or write a Mach-O file.
"""
from __future__ import annotations

from pathlib import Path

from oracle.native import _interpret, candidate

_ORIGINAL = "let delta = target_off.wrapping_sub(pc) as i64;"
_CORRECTED = "let delta = target_off.wrapping_sub(pc).cast_signed();"
_GUARD = "if delta < -0x0800_0000 || delta >= 0x0800_0000 || (delta & 3) != 0"
_MOD = 1 << 64
_OK = 253
_SITES = {
    "lib": ("index: usize", "start.wrapping_add(emitted as u64)"
            ".wrapping_add((index as u64).wrapping_mul(4))"),
    "incremental": ("byte_off: u32", "start.wrapping_add(emitted.wrapping_add(byte_off as usize) as u64)"),
}


def _source(src: Path, site: str) -> str:
    text = (src / f"{site}.rt").read_text(encoding="utf-8")
    if text.count(_ORIGINAL) != 1:
        raise ValueError(f"expected one original direct-branch cast in {site}.rt")
    before, line, after = text.partition(_ORIGINAL)
    guard = " ".join(after.split("{", 1)[0].split())
    branch = before.rsplit("FixupKind::Branch { link } => {", 1)
    if (len(branch) != 2 or "let pc =" not in branch[1] or guard != _GUARD or
            "if link { bl_rel(delta >> 2) } else { b_rel(delta >> 2) }"
            not in " ".join(after.split("FixupKind::U32Offset", 1)[0].split())):
        raise ValueError(f"review changed direct branch in {site}.rt")
    operand, pc = _SITES[site]
    return f"""mod arm64;
use arm64::*;

fn {site}_branch(start: u64, emitted: usize, {operand}, target_off: u64, link: bool) -> u32 {{
    let pc = {pc};
    {line}
    {guard} {{ return 0; }}
    if link {{ bl_rel(delta >> 2) }} else {{ b_rel(delta >> 2) }}
}}
"""


def _cases():
    reach = 1 << 27
    for start in (0, 0x10000C000, (1 << 63) - 16, _MOD - 8):
        for distance in (-2**63, -reach - 4, -reach - 1, -reach, -reach + 1,
                         -reach + 4, -64, -8, -4, -3, -2, -1, 0, 1, 2, 3,
                         4, 8, 64, reach - 4, reach - 1, reach, reach + 4, 2**63 - 1):
            for link in (False, True):
                yield start, 12, 2, (start + 20 + distance) % _MOD, link
    # Wrapping of the word-index scaling and the combined byte offset.
    for link in (False, True):
        yield 0, 4, 2**62 + 3, 0, link
        yield 4, _MOD - 4, 2, 12, link
    # Extracted distance_demo at its image offsets and relocated addresses.
    for slide in (0, 0x100000000):
        yield slide + 0xC000, 0, 3, slide + 0xC2AC, False
        yield slide + 0xC000, 0, 10, slide + 0xC784, True
        yield slide + 0xC000, 0x784, 3, slide + 0xC2AC, False


def _delta(row):
    start, emitted, index, target, _ = row
    return (target - start - emitted - 4 * index + 2**63) % _MOD - 2**63


def _expected(row):
    words, residual = divmod(_delta(row), 4)
    if residual or not -(1 << 25) <= words < (1 << 25):
        return 0
    return ((37 if row[-1] else 5) << 26) | (words % (1 << 26))


def _program(source, site, rows, wrong=False):
    body = [source, "fn main() -> u8 {"]
    for i, row in enumerate(rows, 1):
        start, emitted, index, target, link = row
        # The incremental linker receives a precomputed u32 byte offset.
        # On these fixtures the scaled index is the same modulo 2^64.
        operand = index if site == "lib" else (4 * index) % 2**32
        args = f"{start}, {emitted}, {operand}, {target}, {str(link).lower()}"
        word = _expected(row)
        if wrong and i == len(rows):
            word ^= 1
        body.append(f"    if {site}_branch({args}) != {word} {{ return {i}; }}")
    body.append(f"    {_OK}\n}}\n")
    return "\n".join(body)


def verify(repo: Path, work: Path) -> None:
    src = repo.resolve() / "rattle/compiler/backend/arm64/src"
    module = candidate((src / "arm64.rt").read_text(encoding="utf-8"))
    rows = list(_cases())
    forward = [r for r in rows if _delta(r) >= 0]
    if (len(rows) != 202 or len(set(rows)) != len(rows) or len(rows) >= _OK
            or [_expected(r) for r in rows[-6:]] != [0x140000A8, 0x940001D7, 0x17FFFEC7] * 2):
        raise ValueError("direct linker test coverage changed")
    work.mkdir(parents=True, exist_ok=True)
    for site in _SITES:
        original = _source(src, site)
        fixed = original.replace(_ORIGINAL, _CORRECTED)
        for label, data in (("backward", rows[-1:]), ("overflow", rows[:1])):
            result = _interpret(repo.resolve(), work / f"{site}-{label}", module,
                                _program(original, site, data))
            if not result.startswith(f"faulted: LossyCast\n  thread 0, in enc::{site}_branch "):
                raise ValueError(f"expected original {site} {label} LossyCast, got {result}")
        for label, source, data, expected in (("nonnegative", original, forward, _OK),
                                              ("fixed", fixed, rows, _OK),
                                              ("wrong", fixed, rows, len(rows))):
            result = _interpret(repo.resolve(), work / f"{site}-{label}", module,
                                _program(source, site, data, wrong=label == "wrong"))
            if result != f"returned {expected}":
                raise ValueError(f"strict MIR {site} {label} expected {expected}, got {result}")
        print(f"PASS strict MIR {site} guard fixture: reproduced original LossyCast, "
              f"{len(forward)} nonnegative checks, {len(rows)} with cast_signed, "
              "rejected changed final word", flush=True)
