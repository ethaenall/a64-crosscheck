# SPDX-License-Identifier: Apache-2.0
"""Verify AnTT contracts on an annotated standalone copy of Rattle's arm64.rt.

The local patch repairs mask_signed. Only the standalone fixture omits two
derive attributes and replaces lsl_imm's two wrapping subtractions by checked
subtraction, with both additional proof obligations discharged in fields.antt.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = "rattle/compiler/backend/arm64/src/arm64.rt"

# Specification constants are independent of source extraction. Each tag
# specifies an instruction layout, not a pattern matched in the input file.
CONSTANTS = {
    "RET": 0xD65F03C0, "NOP": 0xD503201F, "YIELD": 0xD503203F,
    "DMB_ISH": 0xD5033BBF, "CLREX": 0xD5033F5F,
}
REGISTER = {
    "add_reg": 0x8B000000, "add_sp_reg": 0x8B206000, "sub_sp_reg": 0xCB206000,
    "adds_reg": 0xAB000000, "adc_reg": 0x9A000000, "adcs_reg": 0xBA000000,
    "sub_reg": 0xCB000000, "subs_reg": 0xEB000000, "sbc_reg": 0xDA000000,
    "sbcs_reg": 0xFA000000, "and_reg": 0x8A000000, "orr_reg": 0xAA000000,
    "eor_reg": 0xCA000000, "lslv": 0x9AC02000, "lsrv": 0x9AC02400,
    "asrv": 0x9AC02800, "rorv": 0x9AC02C00, "lslv32": 0x1AC02000,
    "lsrv32": 0x1AC02400, "asrv32": 0x1AC02800, "rorv32": 0x1AC02C00,
    "mul": 0x9B007C00, "umulh": 0x9BC07C00, "smulh": 0x9B407C00,
    "udiv": 0x9AC00800, "sdiv": 0x9AC00C00,
}
IMMEDIATE = {
    "add_imm": 0x91000000, "add_imm12": 0x91400000, "sub_imm": 0xD1000000,
    "sub_imm12": 0xD1400000, "adds_imm": 0xB1000000, "subs_imm": 0xF1000000,
}
PAIR = {
    "clz": (0xDAC01000, "rd", "rn"), "rbit": (0xDAC00000, "rd", "rn"),
    "rev64": (0xDAC00C00, "rd", "rn"), "rev32": (0x5AC00800, "rd", "rn"),
    "rev16": (0x5AC00400, "rd", "rn"), "fcvt_s2d": (0x1E22C000, "fd", "fn_r"),
    "fcvt_d2s": (0x1E624000, "fd", "fn_r"), "cnt_8b": (0x0E205800, "vd", "vn"),
    "addv_8b": (0x0E31B800, "vd", "vn"), "umov_b0": (0x0E013C00, "rd", "vn"),
}
TWO = "(rn % 32) * 32 + rd % 32"
THREE = "(rm % 32) * 65536 + " + TWO
IMM = "(imm % 4096) * 1024 + " + TWO
HELPERS = {"rd_rn": TWO, "rd_rn_rm": THREE, "rd_rn_imm12": IMM}


def layouts():
    for name, base in REGISTER.items():
        high, low = divmod(base, 1 << 21)
        yield name, f"{base:#x} + {THREE}", [
            f"insert_regs {high} {low // 1024} (known.args.rm % 32) "
            "((known.args.rn % 32) * 32 + known.args.rd % 32) omega omega omega"]
    for name, base in IMMEDIATE.items():
        yield name, f"{base:#x} + {IMM}", [
            f"mul-two-pow-bit_or 22 {base >> 22} known.rd_rn_imm12.result grind_qf"]
    for name, (base, rd, rn) in PAIR.items():
        yield name, f"{base:#x} + ({rn} % 32) * 32 + {rd} % 32", [
            f"mul-two-pow-bit_or 10 {base >> 10} known.rd_rn.result grind_qf"]
    yield "cmp_reg", "0xeb00001f + (rm % 32) * 65536 + (rn % 32) * 32", []
    yield "neg_reg", "0xcb0003e0 + (rm % 32) * 65536 + rd % 32", []
    yield "cmp_imm", "0xf100001f + (imm % 4096) * 1024 + (rn % 32) * 32", []
    yield "cmn_imm", "0xb100001f + (imm % 4096) * 1024 + (rn % 32) * 32", []
    yield "mov_sp", "0x91000000 + " + TWO, []
    for name, base in (("mov_reg", 0xAA0003E0), ("mvn_reg", 0xAA2003E0)):
        yield name, f"{base:#x} + (rm % 32) * 65536 + rd % 32", [
            "bit_and-two-pow-sub-one 5 known.args.rm", "bit_and-two-pow-sub-one 5 known.args.rd",
            f"insert_rm {base >> 21} 992 (known.args.rm % 32) omega omega",
            f"mul-two-pow-bit_or 5 ({base >> 5} + (known.args.rm % 32) * 2048) (known.args.rd % 32) omega"]
    for name, base in (("br", 0xD61F0000), ("blr", 0xD63F0000)):
        yield name, f"{base:#x} + (rn % 32) * 32", [
            "bit_and-two-pow-sub-one 5 known.args.rn",
            f"mul-two-pow-bit_or 10 {base >> 10} ((known.args.rn % 32) * 32) omega"]
    for name, base in (("svc", 0xD4000001), ("brk", 0xD4200000)):
        yield name, f"{base:#x} + (imm16 % 65536) * 32", [
            "bit_and-two-pow-sub-one 16 known.args.imm16",
            f"insert_trap {base >> 21} {base % 32} (known.args.imm16 % 65536) omega omega"]
    yield "udf", "imm16 % 65536", ["bit_and-two-pow-sub-one 16 known.args.imm16"]
    for name, base in (("movz", 0xD2800000), ("movk", 0xF2800000), ("movn", 0x92800000)):
        yield name, f"{base:#x} + (hw % 4) * 2097152 + (imm16 % 65536) * 32 + rd % 32", [
            "bit_and-two-pow-sub-one 2 known.args.hw",
            "bit_and-two-pow-sub-one 16 known.args.imm16",
            "bit_and-two-pow-sub-one 5 known.args.rd",
            f"mul-two-pow-bit_or 23 {base >> 23} ((known.args.hw % 4) * 2097152) omega",
            f"mul-two-pow-bit_or 21 ({base >> 21} + known.args.hw % 4) ((known.args.imm16 % 65536) * 32) omega",
            f"mul-two-pow-bit_or 5 ({base >> 5} + (known.args.hw % 4) * 65536 + known.args.imm16 % 65536) (known.args.rd % 32) omega"]
    for name, base in (("ubfm64", 0xD3400000), ("sbfm64", 0x93400000)):
        yield name, f"{base:#x} + (immr % 64) * 65536 + (imms % 64) * 1024 + {TWO}", [
            "bit_and-two-pow-sub-one 6 known.args.immr",
            "bit_and-two-pow-sub-one 6 known.args.imms",
            f"mul-two-pow-bit_or 22 {base >> 22} ((known.args.immr % 64) * 65536) omega",
            f"mul-two-pow-bit_or 16 ({base >> 16} + known.args.immr % 64) ((known.args.imms % 64) * 1024) omega",
            f"mul-two-pow-bit_or 10 ({base >> 10} + (known.args.immr % 64) * 64 + known.args.imms % 64) known.rd_rn.result grind_qf"]
    yield "msub", "0x9b008000 + (rm % 32) * 65536 + (ra % 32) * 1024 + " + TWO, [
        "bit_and-two-pow-sub-one 5 known.args.rm", "bit_and-two-pow-sub-one 5 known.args.ra",
        f"insert_rm {0x9b000000 >> 21} 32768 (known.args.rm % 32) omega omega",
        f"mul-two-pow-bit_or 15 ({0x9b008000 >> 15} + (known.args.rm % 32) * 2) ((known.args.ra % 32) * 1024) omega",
        f"mul-two-pow-bit_or 10 ({0x9b008000 >> 10} + (known.args.rm % 32) * 64 + known.args.ra % 32) known.rd_rn.result grind_qf"]
    for name, base in (("lsr_imm", 0xD340FC00), ("asr_imm", 0x9340FC00)):
        yield name, f"{base:#x} + (k % 64) * 65536 + {TWO}", ["bit_and-two-pow-sub-one 6 known.args.k"]


def corrected(source: str) -> str:
    """Apply only the proposed strict-mode fix to a full arm64.rt text."""
    old = """fn mask_signed(bits: u32, v: i64) -> u32 {
    let mask = if bits >= 32 {
        u32::MAX
    } else {
        1u32.wrapping_shl(bits).wrapping_sub(1)
    };
    (v as u32) & mask
}"""
    new = """fn mask_signed(bits: u32, v: i64) -> u32 {
    let mask = if bits >= 32 {
        0xFFFF_FFFF
    } else {
        (1u32 << bits) - 1
    };
    (v & (mask as i64)) as u32
}"""
    if source.count(old) != 1:
        raise ValueError("unexpected mask_signed source")
    return source.replace(old, new)

WIDTH = "B8 B16 B32 B64".split()
COND = "Eq Ne Hs Lo Mi Pl Vs Vc Hi Ls Ge Lt Gt Le".split()


def index_of(argument, names):
    cases = " | ".join(f"types.{name} ↦ {number}" for number, name in enumerate(names))
    return f"(elim {argument} [ {cases} ])"


def cases(names, subject="known.match-self.branch"):
    term = "grind_qf"
    for i in reversed(range(len(names) - 1)):
        target = f"remaining{i}" if i else subject
        term = f"elim {target} [ inl way ↦ grind_qf | inr remaining{i + 1} ↦\n    {term} ]"
    return term


def signed_layouts():
    def low(arg, bits):
        return f"((modulo {arg} (2 ^ 64)) % {1 << bits})"

    for name, base in (("b_rel", 0x14000000), ("bl_rel", 0x94000000)):
        yield name, f"{base:#x} + {low('words', 26)}", [
            f"mul-two-pow-bit_or 26 {base >> 26} known.mask_signed.result grind_qf"]
    for name, base in (("b_cond", 0x54000000), ("cbz", 0xb4000000), ("cbnz", 0xb5000000)):
        target = index_of('c', COND) if name == "b_cond" else "(rt % 32)"
        proof = "known.code.result grind_qf" if name == "b_cond" else "(known.args.rt % 32) omega"
        facts = [] if name == "b_cond" else ["bit_and-two-pow-sub-one 5 known.args.rt"]
        yield name, f"{base:#x} + {low('words', 19)} * 32 + {target}", facts + [
            f"mul-two-pow-bit_or 24 {base >> 24} (known.mask_signed.result * 32) grind_qf",
            f"mul-two-pow-bit_or 5 ({base >> 5} + known.mask_signed.result) {proof}"]
    for name, base in (("stp_pre", 0xa9800000), ("ldp_post", 0xa8c00000),
                       ("stp_off", 0xa9000000), ("ldp_off", 0xa9400000)):
        yield name, (f"{base:#x} + {low('offset_words', 7)} * 32768 + (rt2 % 32) * 1024 "
                     "+ (rn % 32) * 32 + rt % 32"), [
            "bit_and-two-pow-sub-one 5 known.args.rt2",
            f"mul-two-pow-bit_or 22 {base >> 22} (known.mask_signed.result * 32768) grind_qf",
            f"mul-two-pow-bit_or 15 ({base >> 15} + known.mask_signed.result) ((known.args.rt2 % 32) * 1024) omega",
            f"mul-two-pow-bit_or 10 ({base >> 10} + known.mask_signed.result * 32 + known.args.rt2 % 32) known.rd_rn.result grind_qf"]
    for name, base in (("ldur", 0x38400000), ("stur", 0x38000000)):
        yield name, (f"{index_of('w', WIDTH)} * 1073741824 + {base:#x} + {low('offset', 9)} * 4096 "
                     "+ (rn % 32) * 32 + rt % 32"), [
            f"mul-two-pow-bit_or 30 known.bits.result {base} omega",
            f"mul-two-pow-bit_or 21 (known.bits.result * 512 + {base >> 21}) (known.mask_signed.result * 4096) grind_qf",
            f"mul-two-pow-bit_or 10 (known.bits.result * 1048576 + {base >> 10} + known.mask_signed.result * 4) known.rd_rn.result grind_qf"]
    imm = low('delta_bytes', 21)
    yield "adr", f"({imm} % 4) * 536870912 + 0x10000000 + ({imm} / 4) * 32 + rd % 32", [
        "bit_and-two-pow-sub-one 5 known.args.rd",
        "bit_and-two-pow-sub-one 2 known.mask_signed-imm.result",
        "bit_and-two-pow-sub-one 19 (known.mask_signed-imm.result / 4)",
        "mul-two-pow-bit_or 29 known.lo.result 268435456 omega",
        "mul-two-pow-bit_or 24 (known.lo.result * 32 + 16) (known.hi.result * 32) (grind_qf (bit_and-two-pow-sub-one 19 (known.mask_signed-imm.result / 4)))",
        "mul-two-pow-bit_or 5 (known.lo.result * 16777216 + 8388608 + known.hi.result) (known.args.rd % 32) omega"]


def memory_layouts():
    width = f"{index_of('w', WIDTH)} * 1073741824"
    pair = "(rn % 32) * 32 + rt % 32"
    for name, base in (("ldr_uoff", 0x39400000), ("str_uoff", 0x39000000)):
        yield name, f"{width} + {base:#x} + (scaled % 4096) * 1024 + {pair}", [
            f"mul-two-pow-bit_or 30 known.bits.result {base} omega",
            f"mul-two-pow-bit_or 22 (known.bits.result * 256 + {base >> 22}) known.rd_rn_imm12.result grind_qf"]
    for name, base in (("ldar", 0x08dffc00), ("stlr", 0x089ffc00), ("ldaxr", 0x085ffc00)):
        yield name, f"{width} + {base:#x} + {pair}", [
            f"mul-two-pow-bit_or 30 known.bits.result {base} omega",
            f"mul-two-pow-bit_or 10 (known.bits.result * 1048576 + {base >> 10}) known.rd_rn.result grind_qf"]
    for name, base in (("stlxr", 0x0800fc00), ("swpal", 0x38e08000), ("ldaddal", 0x38e00000),
                       ("ldclral", 0x38e01000), ("ldeoral", 0x38e02000), ("ldsetal", 0x38e03000),
                       ("ldsmaxal", 0x38e04000), ("ldsminal", 0x38e05000), ("ldumaxal", 0x38e06000),
                       ("lduminal", 0x38e07000), ("casal", 0x08e0fc00)):
        yield name, f"{width} + {base:#x} + (rs % 32) * 65536 + {pair}", [
            f"mul-two-pow-bit_or 30 known.bits.result {base} omega",
            "bit_and-two-pow-sub-one 5 known.args.rs",
            f"insert_rm (known.bits.result * 512 + {base >> 21}) {base % 65536} (known.args.rs % 32) omega omega",
            f"mul-two-pow-bit_or 10 (known.bits.result * 1048576 + {base >> 10} + (known.args.rs % 32) * 64) known.rd_rn.result grind_qf"]


def control_layouts():
    for name, base in (("uxt", 0xd3400000), ("sxt", 0x93400000)):
        options = [f"types.B{w} ↦ {base + (w - 1) * 1024:#x} + {TWO}" for w in (8, 16, 32)]
        options.append("types.B64 ↦ 0xaa0003e0 + (rn % 32) * 65536 + rd % 32")
        yield name, "(elim w [ " + " | ".join(options) + " ])", cases(WIDTH, "known.match-w.branch")
    base = 0x9a800000
    yield "csel", f"{base:#x} + (rm % 32) * 65536 + {index_of('c', COND)} * 4096 + {TWO}", [
        "bit_and-two-pow-sub-one 5 known.args.rm",
        f"mul-two-pow-bit_or 21 {base >> 21} ((known.args.rm % 32) * 65536) omega",
        f"mul-two-pow-bit_or 16 ({base >> 16} + known.args.rm % 32) (known.code.result * 4096) grind_qf",
        f"mul-two-pow-bit_or 10 ({base >> 10} + (known.args.rm % 32) * 64 + known.code.result * 4) known.rd_rn.result grind_qf"]


    base = 0x9a9f07e0
    yield "cset", f"{base:#x} + {index_of('c', INVERSE)} * 4096 + rd % 32", [
        "bit_and-two-pow-sub-one 5 known.args.rd",
        f"insert_code {base >> 16} {base % 65536} known.code.result omega grind_qf",
        f"mul-two-pow-bit_or 5 ({base >> 5} + known.code.result * 128) (known.args.rd % 32) omega"]


INVERSE = [COND[i ^ 1] for i in range(len(COND))]


def float_layouts():
    for name, base in (("fadd", 0x1e202800), ("fsub", 0x1e203800), ("fmul", 0x1e200800),
                       ("fdiv", 0x1e201800), ("fmin", 0x1e205800), ("fmax", 0x1e204800),
                       ("fminnm", 0x1e207800), ("fmaxnm", 0x1e206800)):
        yield name, (f"{base:#x} + cond d 2 0 * 2097152 + (fm % 32) * 65536 "
                     "+ (fn_r % 32) * 32 + fd % 32"), [
            f"insert_float {base >> 23} {base % (1 << 23)} known.args.d omega",
            f"insert_regs ({base >> 21} + cond known.args.d 2 0) {(base % 65536) >> 10} (known.args.fm % 32) "
            "((known.args.fn_r % 32) * 32 + known.args.fd % 32) omega omega omega"]
    for name, base in (("fsqrt", 0x1e21c000), ("fabs", 0x1e20c000), ("fneg", 0x1e214000),
                       ("frintz", 0x1e25c000), ("frintm", 0x1e254000), ("frintp", 0x1e24c000),
                       ("frinta", 0x1e264000), ("frintn", 0x1e244000)):
        yield name, f"{base:#x} + cond d 2 0 * 2097152 + (fn_r % 32) * 32 + fd % 32", [
            f"insert_float {base >> 23} {base % (1 << 23)} known.args.d omega",
            f"mul-two-pow-bit_or 10 ({base >> 10} + cond known.args.d 2 0 * 2048) known.rd_rn.result grind_qf"]
    for name, base, dest, source in (("fmov_from_gpr", 0x1e270000, "fd", "rn"),
                                     ("fmov_to_gpr", 0x1e260000, "rd", "fn_reg")):
        wide = base + 0x80400000
        yield name, f"cond is_double {wide:#x} {base:#x} + ({source} % 32) * 32 + {dest} % 32", (
            "elim known.if-is_double.branch [\n"
            f"    inl way ↦ grind_qf (mul-two-pow-bit_or 10 {wide >> 10} way.rd_rn.result grind_qf) |\n"
            f"    inr way ↦ grind_qf (mul-two-pow-bit_or 10 {base >> 10} way.rd_rn-else-is_double.result grind_qf) ]")
    base = 0x1f000000
    yield "fmadd", (f"{base:#x} + cond d 2 0 * 2097152 + (fm % 32) * 65536 + "
                    "(fa % 32) * 1024 + (fn_r % 32) * 32 + fd % 32"), [
        f"insert_float {base >> 23} 0 known.args.d omega",
        "bit_and-two-pow-sub-one 5 known.args.fm", "bit_and-two-pow-sub-one 5 known.args.fa",
        f"mul-two-pow-bit_or 21 ({base >> 21} + cond known.args.d 2 0) ((known.args.fm % 32) * 65536) omega",
        f"mul-two-pow-bit_or 16 ({base >> 16} + cond known.args.d 2 0 * 32 + known.args.fm % 32) ((known.args.fa % 32) * 1024) omega",
        f"mul-two-pow-bit_or 10 ({base >> 10} + cond known.args.d 2 0 * 2048 + (known.args.fm % 32) * 64 + known.args.fa % 32) known.rd_rn.result grind_qf"]
    base = 0x1e202000
    yield "fcmp", f"{base:#x} + cond d 2 0 * 2097152 + (fm % 32) * 65536 + (fn_r % 32) * 32", [
        f"insert_float {base >> 23} {base % (1 << 23)} known.args.d omega",
        "bit_and-two-pow-sub-one 5 known.args.fm", "bit_and-two-pow-sub-one 5 known.args.fn_r",
        f"insert_rm ({base >> 21} + cond known.args.d 2 0) {base % 65536} (known.args.fm % 32) omega omega",
        f"mul-two-pow-bit_or 10 ({base >> 10} + cond known.args.d 2 0 * 2048 + (known.args.fm % 32) * 64) ((known.args.fn_r % 32) * 32) omega"]
    for name, base, dest, source in (("fcvtzs", 0x1e380000, "rd", "fn_r"), ("fcvtzu", 0x1e390000, "rd", "fn_r"),
                                     ("scvtf", 0x1e220000, "fd", "rn"), ("ucvtf", 0x1e230000, "fd", "rn")):
        def branch(high):
            op = base + high * (1 << 31)
            return (f"grind_qf (mul-two-pow-bit_or 31 {high} {base} omega, "
                    f"insert_float {op >> 23} {op % (1 << 23)} known.args.d omega, "
                    f"mul-two-pow-bit_or 10 ({op >> 10} + cond known.args.d 2 0 * 2048) known.rd_rn.result grind_qf)")
        yield name, (f"cond int64 2147483648 0 + {base:#x} + cond d 2 0 * 2097152 "
                     f"+ ({source} % 32) * 32 + {dest} % 32"), (
            f"elim known.if-int64.branch [\n    inl way ↦ {branch(1)} |\n    inr way ↦ {branch(0)} ]")


def all_layouts():
    yield from layouts()
    yield from signed_layouts()
    yield from memory_layouts()
    yield from control_layouts()
    yield from float_layouts()


def theorem(name, facts):
    term = facts if isinstance(facts, str) else "grind_qf"
    if facts and not isinstance(facts, str):
        term += " (\n    " + ",\n    ".join(facts) + ")"
    return f"pub {name} {{𝓁}} : needs.{name}-goal {{𝓁}}\n{name} known = {term}"


def generate(src):
    """Annotate the private standalone copy of arm64.rt, with no external imports."""
    source = corrected(src)
    derives = "#[derive(Clone, Copy, PartialEq, Eq)]\n"
    if source.count(derives) != 2:
        raise ValueError("unexpected derives")
    source = source.replace(derives, "")
    changes = [("64u32.wrapping_sub(s)", "64u32 - s"), ("63u32.wrapping_sub(s)", "63u32 - s")]
    for before, after in changes:
        if source.count(before) != 1:
            raise ValueError("unexpected lsl_imm source")
        source = source.replace(before, after)
    prelude = """#![total]

ghost { from RattleIntegers.Integer use modulo };
ghost { from Prim.Native.Nat use min };
ghost { from std.Bool use cond };

"""
    proofs = [(HERE / "fields.antt").read_text(encoding="utf-8").rstrip()]
    contracts = {key: f"result ≡ {formula}" for key, formula in HELPERS.items()}
    contracts.update({
        "bits": f"(result < 4) × (result ≡ {index_of('self', WIDTH)})",
        "code": f"(result < 14) × (result ≡ {index_of('self', COND)})",
        "invert": f"{index_of('result', COND)} + 0 ≡ {index_of('self', INVERSE)}",
        "bytes": "result ≡ (elim self [ types.B8 ↦ 1 | types.B16 ↦ 2 | types.B32 ↦ 4 | types.B64 ↦ 8 ])",
        "from_bytes": ("(n ≤ 1 → result ≡ types.B8) × (n ≡ 2 → result ≡ types.B16) × "
                       "((2 < n) × (n ≤ 4) → result ≡ types.B32) × (4 < n → result ≡ types.B64)"),
        "arg_reg": "(index < 8 → result ≡ index) × (8 ≤ index → result ≡ 0)",
        "mask_signed": "result ≡ (modulo v (2 ^ 64)) % (2 ^ (min bits 32))",
        "ftype": "result ≡ cond is_double 2 0 * 2097152",
        "lsl_imm": ("(k % 64 ≡ 0 → result ≡ 0xaa0003e0 + (rn % 32) * 65536 + rd % 32) × "
                    "(0 < k % 64 → result ≡ 0xd3400000 + (64 - k % 64) * 65536 + "
                    "(63 - k % 64) * 1024 + (rn % 32) * 32 + rd % 32)"),
    })
    for name, variants in (("Width-bits", WIDTH), ("Width-bytes", WIDTH), ("Cond-code", COND), ("Cond-invert", COND)):
        proofs.append(theorem(f"impl-{name}-returns", cases(variants)))
    proofs.append(theorem("impl-Cond-code-cast-result", []))
    proofs.append(theorem("arg_reg-returns", cases(range(9), "known.match-index.branch")))
    for name, formula, facts in all_layouts():
        if name in contracts:
            raise ValueError(f"duplicate contract {name}")
        contracts[name] = f"result ≡ {formula}"
        proofs.append(theorem(name + "-returns", facts))

    def annotate(match):
        indent, signature, name = match.groups()
        formula = contracts.pop(name)
        return f"{indent}{signature}\n{indent}    ensures {{ {formula} }}\n{indent}{{"

    source = re.sub(r"^( *)(\b(?:pub )?fn (\w+)\([^()\n]*\) -> \w+) \{$", annotate, source, flags=re.M)
    if contracts:
        raise ValueError(f"unmatched contracts {list(contracts)}")
    for key, expected in CONSTANTS.items():
        wrapper = "fixed_" + key.lower()
        source += (f"\nfn {wrapper}() -> u32\n    ensures {{ result ≡ {expected:#x} }}\n"
                   f"{{\n    {key}\n}}\n")
        proofs.append(theorem(wrapper + "-returns", []))
    main = """fn main() -> u8
    ensures { result ≡ 42 }
{
    if b_rel(-1) == 402653183 { 42 } else { 1 }
}"""
    return prelude + source + "\n" + main + "\n", "\n\n".join(proofs) + "\n"


def patch(src: str) -> str:
    return "".join(difflib.unified_diff(
        src.splitlines(keepends=True), corrected(src).splitlines(keepends=True),
        fromfile=f"a/{SOURCE}", tofile=f"b/{SOURCE}", n=1))


def _old_cast(src):
    # Restrict the control to the faulty cast, without the core library operations.
    expression = re.findall(r"^    \(v as u32\) & mask$", src, flags=re.M)
    if len(expression) != 1:
        raise ValueError("missing original cast")
    return ("#![total]\nfn old_cast(v: i64, mask: u32) -> u32 {\n" + expression[0] +
            "\n}\nfn main() -> u8 {\n    42\n}\n")


def _check(repo, work, case, source, proofs, rejection=()):
    folder = work / case
    folder.mkdir()
    rt, lib = folder / "encoder.rt", folder / "proofs.antt"
    rt.write_text(source, encoding="utf-8")
    lib.write_text(proofs, encoding="utf-8")
    binary = folder / "encoder"
    theorem_file = folder / "proof/encoder.theorem"
    cmd = [sys.executable, "-B", str(repo / "rattle/bootstrap/macos/prove_macos.py"),
           "--rattle", str(repo / "build/rattle"), "--work", str(theorem_file.parent),
           "--logic-cache", str(work / "logic"), "-j", "4",
           "--target", "arm64-macos", "--crate-name", "encoder",
           "--proof", f"Lib.antt={lib}", str(rt), str(binary)]
    check = subprocess.run(cmd, cwd=folder, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=300)
    log = folder / "proof.log"
    log.write_text(check.stdout, encoding="utf-8")
    tail = "\n".join(check.stdout.splitlines()[-30:])[-4000:]
    if rejection:
        required = ("the goal does not follow", "found 1 error\n",
                    "rattle theorem failed with exit code 1", *rejection)
        if (check.returncode != 1 or binary.exists() or theorem_file.exists()
                or check.stdout.count("\nerror:") != 1
                or any(fragment not in check.stdout for fragment in required)):
            raise RuntimeError(f"{case} did not fail at the expected goal, see {log}\n{tail}")
        return
    if (check.returncode or "checked all 42 logic libraries" not in check.stdout
            or "theorem PROVED" not in check.stdout
            or "VERDICT PASSED" not in check.stdout or not binary.is_file()
            or not theorem_file.is_file() or not theorem_file.stat().st_size):
        raise RuntimeError(f"standalone logic, theorem or verdict check failed, see {log}\n{tail}")
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", str(binary)],
                   cwd=folder, check=True, timeout=30)
    result = subprocess.run([str(binary)], cwd=folder, timeout=10)
    if result.returncode != 42:
        raise RuntimeError(f"b_rel(-1) smoke test exited with {result.returncode}\n{tail}")
    return {
        "fixture_sha256": hashlib.sha256(rt.read_bytes()).hexdigest(),
        "proofs_sha256": hashlib.sha256(lib.read_bytes()).hexdigest(),
        "theorem_bytes": theorem_file.stat().st_size,
        "theorem_sha256": hashlib.sha256(theorem_file.read_bytes()).hexdigest(),
        "logic_libraries_checked": 42, "theorem": "PROVED", "verdict": "PASSED",
        "native_exit": result.returncode,
    }


def verify(repo: Path, work: Path) -> dict:
    """Verify in a new or empty private directory. Preserve logs and proof files."""
    repo, work = Path(repo).resolve(), Path(work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()):
        raise ValueError(f"expected an empty proof output directory: {work}")
    src = (repo / SOURCE).read_text(encoding="utf-8")
    if patch(src) != (HERE / "mask-signed.patch").read_text(encoding="utf-8"):
        raise ValueError("standalone fix differs from the patch")
    source, proofs = generate(src)
    bodies = re.findall(r"^(?:    )?(?:pub )?fn (\w+)\(", src, re.M)
    encoders = {n for n, _, _ in all_layouts()} | {"lsl_imm"}
    public = set(re.findall(r"^pub fn (\w+)\(", src, re.M))
    if len(bodies) != 130 or len(encoders) != 119 or public != encoders | {"arg_reg"}:
        raise ValueError("encoder inventory changed")
    data = _check(repo, work, "positive", source, proofs)
    if source.count("0x8B00_0000") != 1:
        raise ValueError("unexpected ADD opcode")
    _check(repo, work, "wrong_opcode", source.replace("0x8B00_0000", "0x8C00_0000"),
           proofs, ("add_reg-returns known", "add_reg-ensures-as-written"))
    _check(repo, work, "old_cast", _old_cast(src),
           (HERE / "old_cast.antt").read_text(encoding="utf-8"),
           ("old_cast-cast-result known", "`known.args.v` = `negsuc 0`"))
    data.update({
        "source_sha256": hashlib.sha256(src.encode()).hexdigest(),
        "candidate_sha256": hashlib.sha256(corrected(src).encode()).hexdigest(),
        "functions_and_methods": len(bodies), "instruction_encoders": len(encoders),
        "fixed_instruction_words": len(CONSTANTS),
        "patched": ["mask_signed"], "standalone_checked_subtraction": ["lsl_imm"],
        "rejected_controls": ["wrong_opcode", "old_cast"],
    })
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.repo, args.work), sort_keys=True, indent=2))
