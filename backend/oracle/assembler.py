# SPDX-License-Identifier: Apache-2.0
"""Clang assembler reference for the public instruction encoders in arm64.rt.

No Rattle expression, opcode table or machine-code sample enters the assembly
generation. All inputs are literal operands, including PC-relative deltas.
The Mach-O object is never linked or executed.
"""
from __future__ import annotations

from pathlib import Path
import re
import subprocess
import tempfile

_CONDS = "eq ne hs lo mi pl vs vc hi ls ge lt gt le".split()


def _gpr(index, wide=True, sp=False):
    if sp and index == 31:
        return "sp" if wide else "wsp"
    return ("x" if wide else "w") + ("zr" if index == 31 else str(index))


def _signed(bits):
    half = 1 << (bits - 1)
    return (-half, -half + 1, -half // 2 - 1, -half // 2, -17, -8, -3, -2, -1,
            0, 1, 2, 3, 7, 18, half // 2, half // 2 + 1, half - 2, half - 1)


def _unsigned(bits):
    half = 1 << (bits - 1)
    return (0, 1, 2, 7, 15, 31, 32, 63, 64, 255, 256, half - 1, half, half + 1,
            2 * half // 3, 4 * half // 3, 2 * half - 2, 2 * half - 1)


def _integer(d, n, m, a):
    xd, xn, xm, xa = map(_gpr, (d, n, m, a))
    dst, src = _gpr(d, sp=True), _gpr(n, sp=True)
    u16, u12 = _unsigned(16), _unsigned(12)
    imm = u12[d % len(u12)]
    for hw in range(4):
        literal = u16[(d + hw * 7) % len(u16)]
        for op in ("movz", "movk", "movn"):
            yield op, [d, literal, hw], f"{op} {xd}, #{literal}, lsl #{hw * 16}"
    for op in ("add", "sub"):
        prefix = f"{op} {dst}, {src}, #{imm}"
        yield op + "_imm", [d, n, imm], prefix
        yield op + "_imm12", [d, n, imm], prefix + ", lsl #12"
        yield op + "s_imm", [d, n, imm], f"{op}s {xd}, {src}, #{imm}"
        yield op + "_sp_reg", [d, n, m], f"{op} {dst}, {src}, {xm}, uxtx"
    for op in ("cmp", "cmn"):
        yield op + "_imm", [n, imm], f"{op} {src}, #{imm}"
    yield "mov_reg", [d, m], f"mov {xd}, {xm}"
    yield "mov_sp", [d, n], f"add {dst}, {src}, #0"
    yield "cmp_reg", [n, m], f"cmp {xn}, {xm}"
    yield "neg_reg", [d, m], f"neg {xd}, {xm}"
    yield "mvn_reg", [d, m], f"mvn {xd}, {xm}"
    for op in "add adds sub subs adc adcs sbc sbcs and orr eor".split():
        yield op + "_reg", [d, n, m], f"{op} {xd}, {xn}, {xm}"
    for op in "lslv lsrv asrv rorv".split():
        yield op, [d, n, m], f"{op} {xd}, {xn}, {xm}"
        yield op + "32", [d, n, m], f"{op} {_gpr(d, False)}, {_gpr(n, False)}, {_gpr(m, False)}"
    for op in "mul umulh smulh udiv sdiv".split():
        yield op, [d, n, m], f"{op} {xd}, {xn}, {xm}"
    yield "msub", [d, n, m, a], f"msub {xd}, {xn}, {xm}, {xa}"
    yield "clz", [d, n], f"clz {xd}, {xn}"
    yield "rbit", [d, n], f"rbit {xd}, {xn}"
    yield "rev64", [d, n], f"rev {xd}, {xn}"
    yield "rev32", [d, n], f"rev {_gpr(d, False)}, {_gpr(n, False)}"
    yield "rev16", [d, n], f"rev16 {_gpr(d, False)}, {_gpr(n, False)}"
    for k in (d, 63 - d):
        s = (k * 5 + 13) % 64
        for op in ("ubfm", "sbfm"):
            yield op + "64", [d, n, k, s], f"{op} {xd}, {xn}, #{k}, #{s}"
        for op in ("lsr", "asr", "lsl"):
            # Zero-distance LSL is optimized into a register move in Rattle.
            asm = f"mov {xd}, {xn}" if op == "lsl" and k == 0 else f"{op} {xd}, {xn}, #{k}"
            yield op + "_imm", [d, n, k], asm
    for w in range(4):
        for op in ("u", "s"):
            # Use a 64-bit bitfield extract. UXT[BH] aliases a 32-bit form.
            asm = f"mov {xd}, {xn}" if w == 3 else f"{op}bfx {xd}, {xn}, #0, #{8 << w}"
            yield op + "xt", [w, d, n], asm


def _memory(d, n, m):
    xd, xn, base = _gpr(d), _gpr(n), _gpr(m, sp=True)
    offsets = _signed(7)
    off = offsets[d % len(offsets)]
    operands = [d, n, m, off]
    yield "stp_pre", operands, f"stp {xd}, {xn}, [{base}, #{off * 8}]!"
    yield "ldp_post", operands, f"ldp {xd}, {xn}, [{base}], #{off * 8}"
    for op in ("stp", "ldp"):
        yield op + "_off", operands, f"{op} {xd}, {xn}, [{base}, #{off * 8}]"
    for w, suffix in enumerate(("b", "h", "", "")):
        data, value = _gpr(d, w == 3), _gpr(n, w == 3)
        u12, s9 = _unsigned(12), _signed(9)
        scaled, off = u12[d % len(u12)], s9[d % len(s9)]
        for op in ("ldr", "str"):
            asm = f"{op}{suffix} {data}, [{base}, #{scaled << w}]"
            yield op + "_uoff", [w, d, m, scaled], asm
        for op in ("ldur", "stur"):
            yield op, [w, d, m, off], f"{op}{suffix} {data}, [{base}, #{off}]"
        for op in ("ldar", "stlr", "ldaxr"):
            yield op, [w, d, m], f"{op}{suffix} {data}, [{base}]"
        yield "stlxr", [w, d, n, m], f"stlxr{suffix} {_gpr(d, False)}, {value}, [{base}]"
        for op in ("swpal", "ldaddal", "ldclral", "ldeoral", "ldsetal", "ldsmaxal",
                   "ldsminal", "ldumaxal", "lduminal", "casal"):
            yield op, [w, d, n, m], f"{op}{suffix} {data}, {value}, [{base}]"


def _float(d, n, m, a):
    for double, prefix in enumerate(("s", "d")):
        fd, fn, fm, fa = (f"{prefix}{i}" for i in (d, n, m, a))
        yield "fmov_from_gpr", [double, d, n], f"fmov {fd}, {_gpr(n, double)}"
        yield "fmov_to_gpr", [double, d, n], f"fmov {_gpr(d, double)}, {fn}"
        for op in "fadd fsub fmul fdiv fmin fmax fminnm fmaxnm".split():
            yield op, [double, d, n, m], f"{op} {fd}, {fn}, {fm}"
        for op in "fsqrt fabs fneg frintz frintm frintp frinta frintn".split():
            yield op, [double, d, n], f"{op} {fd}, {fn}"
        yield "fmadd", [double, d, n, m, a], f"fmadd {fd}, {fn}, {fm}, {fa}"
        yield "fcmp", [double, n, m], f"fcmp {fn}, {fm}"
        for wide in (0, 1):
            for op in ("fcvtzs", "fcvtzu"):
                yield op, [wide, double, d, n], f"{op} {_gpr(d, wide)}, {fn}"
            for op in ("scvtf", "ucvtf"):
                yield op, [wide, double, d, n], f"{op} {fd}, {_gpr(n, wide)}"
    yield "fcvt_s2d", [d, n], f"fcvt d{d}, s{n}"
    yield "fcvt_d2s", [d, n], f"fcvt s{d}, d{n}"
    yield "cnt_8b", [d, n], f"cnt v{d}.8b, v{n}.8b"
    yield "addv_8b", [d, n], f"addv b{d}, v{n}.8b"
    yield "umov_b0", [d, n], f"umov {_gpr(d, False)}, v{n}.b[0]"


def _forms():
    for name in ("RET", "NOP", "YIELD", "DMB_ISH", "CLREX"):
        yield name, [], name.lower().replace("_", " ")
    for literal in _unsigned(16):
        for op in ("svc", "udf", "brk"):
            yield op, [literal], f"{op} #{literal}"
    for words in _signed(26):
        for op in ("b", "bl"):
            yield op + "_rel", [words], f"{op} #{words * 4}"
    for c, cond in enumerate(_CONDS):
        for words in _signed(19):
            yield "b_cond", [c, words], f"b.{cond} #{words * 4}"
    for d in range(32):
        # Each column permutes all five-bit registers. The distinct residues
        # modulo four keep writeback bases and status registers disjoint.
        n, m, a = (5 * d + 7) % 32, (13 * d + 2) % 32, (9 * d + 5) % 32
        yield from _integer(d, n, m, a)
        yield from _memory(d, n, m)
        yield from _float(d, n, m, a)
        xd, xn, xm = map(_gpr, (d, n, m))
        for c, cond in enumerate(_CONDS):
            yield "cset", [d, c], f"cset {xd}, {cond}"
            yield "csel", [d, n, m, c], f"csel {xd}, {xn}, {xm}, {cond}"
        s19, s21 = _signed(19), _signed(21)
        words, delta = s19[d % len(s19)], s21[d % len(s21)]
        yield "adr", [d, delta], f"adr {xd}, #{delta}"
        for op in ("cbz", "cbnz"):
            yield op, [d, words], f"{op} {xd}, #{words * 4}"
        for op in ("br", "blr"):
            yield op, [d], f"{op} {xd}"


def _words(dump: str, count: int) -> list[int]:
    lines = dump.splitlines()
    if lines[:2] != ["reference.o:", "(__TEXT,__text) section"]:
        raise ValueError("unexpected otool header")
    words = []
    for line in lines[2:]:
        cells = line.split()
        if (len(words) >= count or not cells or cells[0] != f"{4 * len(words):016x}"
                or len(cells) != 1 + min(4, count - len(words))):
            raise ValueError("noncontiguous assembler output")
        for word in cells[1:]:
            if not re.fullmatch("[0-9a-f]{8}", word):
                raise ValueError("malformed instruction")
            words.append(int(word, 16))
    if len(words) != count:
        raise ValueError("assembler produced the wrong instruction count")
    return words


def samples(work: Path) -> list[tuple[str, list[int], int]]:
    """Return encoder names, numeric operands and Apple clang's reference words."""
    work.mkdir(parents=True, exist_ok=True)
    forms = list(_forms())
    if len({(name, tuple(args)) for name, args, _ in forms}) != len(forms):
        raise ValueError("duplicate assembler inputs")
    with tempfile.TemporaryDirectory(dir=work) as folder:
        src = Path(folder, "reference.s")
        src.write_text(".text\n" + "".join(f"  {line}\n" for _, _, line in forms), encoding="ascii")
        subprocess.run(["/usr/bin/cc", "-c", "-arch", "arm64", "-march=armv8.1-a+lse",
                        "-Wa,--fatal-warnings", src.name, "-o", "reference.o"],
                       cwd=folder, check=True, timeout=90)
        if subprocess.check_output(["/usr/bin/otool", "-r", "reference.o"],
                                   cwd=folder, text=True, timeout=30).strip() != "reference.o:":
            raise ValueError("assembler left unresolved relocations")
        dump = subprocess.check_output(["/usr/bin/otool", "-s", "__TEXT", "__text", "reference.o"],
                                       cwd=folder, text=True, timeout=30)
    result = _words(dump, len(forms))
    return [(name, args.copy(), word) for (name, args, _), word in zip(forms, result)]
