# SPDX-License-Identifier: Apache-2.0
"""Operand layouts, high bits first. Independent of the parser and of the Rattle bodies.

Numeric fields are literal#width. Other fields select low bits of operands.
The full 32-bit shape is checked before Lean elaboration and again by Lean.
"""
from __future__ import annotations

import re

SCHEMAS = {}


def group(names, codes, suffix):
    if len(names.split()) != len(codes):
        raise ValueError(f"missing opcodes in {names}")
    for name, code in zip(names.split(), codes):
        if name in SCHEMAS:
            raise ValueError(f"duplicate layout for {name}")
        SCHEMAS[name] = f"{code} {suffix}"


group("add_reg sub_reg adds_reg subs_reg and_reg orr_reg eor_reg",
      ("0x458#11", "0x658#11", "0x558#11", "0x758#11", "0x450#11", "0x550#11", "0x650#11"),
      "rm 0#6 rn rd")
group("add_sp_reg sub_sp_reg", ("0x459#11", "0x659#11"), "rm 3#3 0#3 rn rd")
group("add_imm sub_imm adds_imm subs_imm add_imm12 sub_imm12",
      ("0x244#10", "0x344#10", "0x2c4#10", "0x3c4#10", "0x245#10", "0x345#10"), "imm:12 rn rd")
group("cmp_imm cmn_imm", ("0x3c4#10", "0x2c4#10"), "imm:12 rn 31#5")
group("movz movk movn", ("0x1a5#9", "0x1e5#9", "0x125#9"), "hw:2 imm16:16 rd")
group("mov_reg mvn_reg neg_reg", ("0x550#11", "0x551#11", "0x658#11"), "rm 0#6 31#5 rd")
group("ldr_uoff str_uoff", ("w 0xe5#8", "w 0xe4#8"), "scaled:12 rn rt")
group("ldur stur", ("w 0x1c2#9", "w 0x1c0#9"), "offset:9 0#2 rn rt")
group("stp_pre stp_off ldp_post ldp_off", ("0x2a6#10", "0x2a4#10", "0x2a3#10", "0x2a5#10"),
      "offset_words:7 rt2 rn rt")
group("b_rel bl_rel", ("5#6", "37#6"), "words:26")
group("cbz cbnz", ("0xb4#8", "0xb5#8"), "words:19 rt")
group("br blr", ("0xd61f#16", "0xd63f#16"), "0#6 rn 0#5")
SCHEMAS.update({
    "cmp_reg": "0x758#11 rm 0#6 rn 31#5",
    "mov_sp": "0x244#10 0#12 rn rd",
    "b_cond": "0x54#8 words:19 0#1 c",
    "RET": "0xd65f03c0#32", "NOP": "0xd503201f#32", "YIELD": "0xd503203f#32",
    "DMB_ISH": "0xd5033bbf#32", "CLREX": "0xd5033f5f#32",
})

# Four carry operations and two sets of variable shifts.
group("adc_reg adcs_reg sbc_reg sbcs_reg",
      ("0x4d0#11", "0x5d0#11", "0x6d0#11", "0x7d0#11"), "rm 0#6 rn rd")
for op, tail in (("lslv", 8), ("lsrv", 9), ("asrv", 10), ("rorv", 11)):
    group(f"{op} {op}32", ("0x4d6#11", "0xd6#11"), f"rm {tail}#6 rn rd")
group("ubfm64 sbfm64", ("0x34d#10", "0x24d#10"), "immr:6 imms:6 rn rd")
group("lsr_imm asr_imm", ("0x34d#10", "0x24d#10"), "k:6 63#6 rn rd")
group("mul umulh smulh", ("0x4d8#11", "0x4de#11", "0x4da#11"), "rm 31#6 rn rd")
group("udiv sdiv", ("0x4d6#11 rm 2#6", "0x4d6#11 rm 3#6"), "rn rd")
group("clz rbit rev64 rev32 rev16", ("0xdac0#16 4#6", "0xdac0#16 0#6", "0xdac0#16 3#6",
      "0x5ac0#16 2#6", "0x5ac0#16 1#6"), "rn rd")
SCHEMAS.update({
    "msub": "0x4d8#11 rm 1#1 ra rn rd",
    "adr": "0#1 delta_bytes:2 16#5 adrhi rd",
    "csel": "0x4d4#11 rm c 0#2 rn rd",
    "cset": "0x4d4#11 31#5 inverse 1#2 31#5 rd",
    "svc": "0x6a0#11 imm16:16 1#5",
    "brk": "0x6a1#11 imm16:16 0#5",
    "udf": "0#16 imm16:16",
})

# Exclusive accesses and atomic operations.
group("ldar stlr ldaxr", ("w 0x8df#14", "w 0x89f#14", "w 0x85f#14"), "63#6 rn rt")
group("stlxr casal", ("w 0x40#9", "w 0x47#9"), "rs 63#6 rn rt")
for i, op in enumerate(("ldaddal", "ldclral", "ldeoral", "ldsetal", "ldsmaxal",
                        "ldsminal", "ldumaxal", "lduminal", "swpal")):
    SCHEMAS[op] = f"w 0x1c7#9 rs {i}#4 0#2 rn rt"

# A scalar precision bit and (when needed) a separate integer-size bit.
group("fmov_from_gpr fmov_to_gpr", ("is_double 0x3c#8 is_double 0x27#6 0#6 rn fd",
      "is_double 0x3c#8 is_double 0x26#6 0#6 fn_reg rd"), "")
for op, tail in (("fmul", 2), ("fdiv", 6), ("fadd", 10), ("fsub", 14), ("fmax", 18),
                 ("fmin", 22), ("fmaxnm", 26), ("fminnm", 30)):
    SCHEMAS[op] = f"0x3c#9 d 1#1 fm {tail}#6 fn_r fd"
for op, field in (("fsqrt", 7), ("fabs", 3), ("fneg", 5), ("frintz", 23),
                  ("frintm", 21), ("frintp", 19), ("frinta", 25), ("frintn", 17)):
    SCHEMAS[op] = f"0x3c#9 d 1#1 {field}#7 0#4 fn_r fd"
SCHEMAS.update({
    "fmadd": "0x3e#9 d 0#1 fm 0#1 fa fn_r fd",
    "fcmp": "0x3c#9 d 1#1 fm 8#6 fn_r 0#5",
    "fcvt_s2d": "0x1e22#16 48#6 fn_r fd",
    "fcvt_d2s": "0x1e62#16 16#6 fn_r fd",
    "cnt_8b": "0x0e20#16 22#6 vn vd",
    "addv_8b": "0x0e31#16 46#6 vn vd",
    "umov_b0": "0x0e01#16 15#6 vn rd",
})
group("fcvtzs fcvtzu", ("int64 0x3c#8 d 56#6", "int64 0x3c#8 d 57#6"), "0#6 fn_r rd")
group("scvtf ucvtf", ("int64 0x3c#8 d 34#6", "int64 0x3c#8 d 35#6"), "0#6 rn fd")

# Aliases which can instead select the bitfield instruction.
MOVE = "0x550#11 rn 0#6 31#5 rd"


def concat(layout):
    fields = []
    total = 0
    for token in layout.split():
        if "#" in token:
            base, bits = token.split("#")
            width = int(bits)
            if not 0 <= int(base, 0) < 1 << width:
                raise ValueError(token)
            field = token
        elif token == "adrhi":
            width, field = 19, "(delta_bytes >>> 2).setWidth 19"
        elif token == "inverse":
            width, field = 4, "(c ^^^ 1#4)"
        elif token in ("d", "is_double", "int64"):
            width, field = 1, f"(if {token} then 1#1 else 0#1)"
        elif token in ("w", "c"):
            width, field = (2 if token == "w" else 4), token
        else:
            var, _, bits = token.partition(":")
            width = int(bits or 5)
            field = f"{var}.setWidth {width}"
        fields.append(field)
        total += width
    if total != 32:
        raise ValueError(f"{total} bits in {layout}")
    return " ++ ".join(fields)


def spec(name):
    if name in ("uxt", "sxt"):
        op = "0x34d" if name == "uxt" else "0x24d"
        expr = concat(MOVE)
        for w in (2, 1, 0):
            value = concat(f"{op}#10 0#6 {(8 << w) - 1}#6 rn rd")
            expr = f"(if w = {w} then {value} else {expr})"
        return expr
    if name == "lsl_imm":
        return (f"(if k &&& 63#32 = 0#32 then {concat(MOVE)} else\n"
                "      0x34d#10 ++ (64#32 - (k &&& 63#32)).setWidth 6 ++ "
                "(63#32 - (k &&& 63#32)).setWidth 6 ++ rn.setWidth 5 ++ rd.setWidth 5)")
    return concat(SCHEMAS[name])


def generate(fs, only=None):
    parts = ["""-- SPDX-License-Identifier: Apache-2.0
import Backend.Fields
import Backend.Generated

namespace Backend.Layout
open Generated
"""]
    for name, f in fs.items():
        if not f.public or (only is not None and name not in only):
            continue
        goal = spec(name)
        parts.append(f"\ntheorem {name}{f.binders()} :\n    Generated.{f.call()} =\n    {goal} := by\n")
        if not f.args:
            parts.append("  rfl\n")
            continue
        seen = []

        def visit(expr):
            for dep in re.findall(r"[a-zA-Z_]\w*", expr):
                if dep in seen:
                    continue
                if dep in fs:
                    seen.append(dep)
                    visit(fs[dep].body)
                elif dep in ("mask_signed", "XZR", "invert", "bits", "code"):
                    seen.append(dep)
        visit(name)
        rules = ", ".join(f"Generated.{d}" for d in seen)
        parts.append(f"  simp only [{rules}]\n")
        if name in ("uxt", "sxt", "lsl_imm"):
            parts.append("  repeat' split\n  all_goals checkFields\n")
        else:
            for var, typ in f.args:
                if typ == "bool":
                    parts.append(f"  all_goals cases {var}\n")
            parts.append("  all_goals checkFields\n")
    return "".join(parts) + "\nend Backend.Layout\n"
