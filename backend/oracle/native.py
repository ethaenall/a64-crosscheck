# SPDX-License-Identifier: Apache-2.0
"""Exercise the actual encoder source with Rattle's strict MIR interpreter.

This is a differential test. No native executable or theorem is produced.
Original and repaired sources are kept separate in a private test directory.
"""
from __future__ import annotations

from pathlib import Path
import re
import subprocess

_ORIGINAL = "(v as u32) & mask"
_REPAIRED = "(v & (mask as i64)) as u32"
_WIDTH = ("B8", "B16", "B32", "B64")
_COND = "Eq Ne Hs Lo Mi Pl Vs Vc Hi Ls Ge Lt Gt Le".split()
_GROUP = 64
_OK = 253


def _literal(kind, n):
    if type(n) is not int:
        raise ValueError("integer operands expected")
    if kind == "u32" and 0 <= n < 2**32:
        return str(n)
    if kind == "i64" and -(2**63) <= n < 2**63:
        return str(n)
    if kind == "Width" and 0 <= n < len(_WIDTH):
        return "Width::" + _WIDTH[n]
    if kind == "Cond" and 0 <= n < len(_COND):
        return "Cond::" + _COND[n]
    if kind == "bool" and n in (0, 1):
        return ("false", "true")[n]
    raise ValueError(f"invalid {kind} argument {n}")


def _calls(source, rows):
    signatures = {
        name: re.findall(r": (\w+)", args)
        for name, args in re.findall(r"^pub fn (\w+)\(([^)]*)\) -> u32", source, re.M)
        if name != "arg_reg"
    }
    signatures.update((key, []) for key in ("RET", "NOP", "YIELD", "DMB_ISH", "CLREX"))
    if set(signatures) != {r[0] for r in rows}:
        raise ValueError("assembler samples must cover every public instruction encoder")
    for name, args, word in rows:
        kinds = signatures[name]
        if len(kinds) != len(args):
            raise ValueError(f"wrong arity for {name}")
        call = name
        if kinds:
            call += "(" + ", ".join(_literal(k, v) for k, v in zip(kinds, args)) + ")"
        yield call, _literal("u32", word)


def _test(source, rows):
    checks = list(_calls(source, rows))
    groups = [checks[i:i + _GROUP] for i in range(0, len(checks), _GROUP)]
    if not 0 < len(groups) < _OK:
        raise ValueError("invalid number of test groups")
    code = ["mod arm64;", "use arm64::*;"]
    for i, group in enumerate(groups, 1):
        code.append(f"fn group_{i}() -> bool {{")
        code.extend(f"    if {call} != {word} {{ return false; }}" for call, word in group)
        code.append("    true\n}")
    code.append("fn main() -> u8 {")
    code.extend(f"    if !group_{i}() {{ return {i}; }}" for i in range(1, len(groups) + 1))
    code.append(f"    {_OK}\n}}\n")
    return "\n".join(code)


def _interpret(repo, work, module, test):
    work.mkdir()
    (work / "arm64.rt").write_bytes(module.encode("utf-8"))
    (work / "main.rt").write_text(test, encoding="utf-8")
    compiler = repo / "build/rattle"
    stage = repo / "build/stage4"
    flags = ["--target", "arm64-macos", "--crate-name", "enc"]
    for cmd in ([compiler, "mir", *flags, "--output", "enc.mir",
                 "--interface", stage / "core.interface", "main.rt"],
                [compiler, "interpret", *flags, "--output", "outcome", stage / "core.mir", "enc.mir"]):
        run = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=240)
        if run.returncode or run.stderr or run.stdout:
            raise RuntimeError(f"unexpected {cmd[1]} result {run.returncode} in {work.name}: "
                               f"{(run.stderr + run.stdout)[:1500]}")
    return (work / "outcome").read_text(encoding="utf-8").strip()


def _change(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected one {old} in the signed-offset helper")
    return source.replace(old, new)


def candidate(source: str) -> str:
    """Same normalized body used for the standalone AnTT signed-mask theorem."""
    fixed = _change(source, _ORIGINAL, _REPAIRED)
    fixed = _change(fixed, "u32::MAX", "0xFFFF_FFFF")
    return _change(fixed, "1u32.wrapping_shl(bits).wrapping_sub(1)", "(1u32 << bits) - 1")


def _expect_cast(outcome, caller):
    # The interpreter exits zero even for a fault. Read its outcome file.
    if not (outcome.startswith("faulted: LossyCast\n") and "in enc::arm64::mask_signed " in outcome
            and f"in enc::arm64::{caller} " in outcome):
        raise ValueError(f"missing signed-offset cast failure in {caller}: {outcome}")


def _cast_controls(repo, work, source, normalized, rows):
    # Each failing program terminates at its first conversion. Run the first
    # negative displacement of every affected instruction in a separate crate.
    checked = set()
    for (name, args, _), (expr, word) in zip(rows, _calls(source, rows)):
        if name not in checked and any(arg < 0 for arg in args):
            test = ("mod arm64;\nuse arm64::*;\n"
                    f"fn main() -> u8 {{ if {expr} == {word} {{ 97 }} else {{ 1 }} }}\n")
            _expect_cast(_interpret(repo, work / name, source, test), name)
            checked.add(name)
    if len(checked) != 12:
        raise ValueError(f"unexpected signed encoder coverage: {sorted(checked)}")
    print(f"REPRODUCED strict MIR LossyCast in {len(checked)} signed encoders", flush=True)

    # Outside the encodable displacement range. Test the conversion boundary
    # only, never assemble or execute a branch using these arguments.
    for value in (2**32 - 1, 2**32):
        test = (f"mod arm64;\nfn main() -> u8 {{ if arm64::b_rel({value}) == "
                f"arm64::b_rel({value % 2**26}) {{ 97 }} else {{ 1 }} }}\n")
        result = _interpret(repo, work / f"boundary-{value}", source, test)
        if value == 2**32:
            _expect_cast(result, "b_rel")
        elif result != "returned 97":
            raise ValueError("original source rejected the largest u32")
        if _interpret(repo, work / f"normalized-{value}", normalized, test) != "returned 97":
            raise ValueError(f"normalized source failed the cast boundary at {value}")
    print("PASS strict MIR cast boundary at 2^32 in normalized copy", flush=True)


def native(repo: Path, work: Path, rows: list) -> int:
    """Return the comparison count per corrected module variant."""
    repo = repo.resolve()
    source = (repo / "rattle/compiler/backend/arm64/src/arm64.rt").read_bytes().decode("utf-8")
    fixed = _change(source, _ORIGINAL, _REPAIRED)
    normalized = candidate(source)
    repro = Path(__file__).with_name("repro.rt").read_text(encoding="utf-8")
    fault = _interpret(repo, work / "original-negative", source, repro)
    _expect_cast(fault, "stp_pre")
    if _interpret(repo, work / "fixed-negative", fixed, repro) != "returned 97":
        raise ValueError("corrected source failed the negative-offset example")
    print("REPRODUCED strict MIR LossyCast for stp_pre(29, 30, 31, -2), corrected copy passes",
          flush=True)
    _cast_controls(repo, work, source, normalized, rows)
    direct = [row for row in rows if all(arg >= 0 for arg in row[1])]
    for name, module, group in (("original", source, direct), ("one-line-repair", fixed, rows),
                                ("normalized-repair", normalized, rows)):
        outcome = _interpret(repo, work / name, module, _test(module, group))
        if outcome != f"returned {_OK}":
            raise ValueError(f"strict MIR {name} failed, expected {_OK}, got {outcome}")
        print(f"PASS strict MIR {name} source, {len(group)} assembler comparisons", flush=True)
    # Ensure the very last comparison is reached and affects the return value.
    bad = list(rows)
    name, args, word = bad[-1]
    bad[-1] = (name, args, word ^ 1)
    result = _interpret(repo, work / "wrong-last-word", normalized, _test(normalized, bad))
    if result != f"returned {(len(bad) - 1) // _GROUP + 1}":
        raise ValueError(f"final wrong reference not detected by strict MIR: {result}")
    print("PASS strict MIR comparison rejected a changed last word", flush=True)
    return len(rows)
