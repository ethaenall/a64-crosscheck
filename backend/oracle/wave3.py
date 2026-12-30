# SPDX-License-Identifier: Apache-2.0
"""Extra results in the bounded straight-line part of the Apple Silicon probe."""
import math
import struct

MASK = (1 << 64) - 1
LSE = ("ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin", "swp")


def signed(x, width):
    sign = 1 << (width - 1)
    return (x & (sign - 1)) - (x & sign)


def double(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def nzcv(raw, carry=False, overflow=False):
    value = raw & MASK
    return ((value >> 63) * 8 + (value == 0) * 4 + carry * 2 + overflow) << 28


def add_flags(x, y, carry):
    raw = x + y + carry
    exact = signed(x, 64) + signed(y, 64) + carry
    return nzcv(raw, raw > MASK, not -(1 << 63) <= exact < 1 << 63)


def expected(x, y, flags):
    u, v = x & 0xffffffff, y & 0xffffffff
    a, b = signed(x, 32), signed(y, 32)
    k, carry = y & 31, (flags >> 1) & 1
    rev = int.from_bytes(u.to_bytes(4, "little"), "big")
    ror = ((y >> 17) | (y << 47)) & MASK
    for value in (
        x*y, x*y+x, x-x*y, a*b, u*v, signed(x, 64)*signed(y, 64) >> 64, x*y >> 64,
        int(f"{x:064b}"[::-1], 2), int.from_bytes(x.to_bytes(8, "little"), "big"),
        rev, ((rev & 65535) << 16) | (rev >> 16), 64-x.bit_length(), ~x,
        x & (y << 3), x | (y >> 31), x ^ (signed(y, 64) >> 63),
        x & ~ror, x | ~ror, x ^ ~ror, x+(b << 4), x-((y & 255) << 1),
        x+y+carry, x-y+carry-1, (u << k) & 0xffffffff, u >> k,
        (a >> k) & 0xffffffff, ((u >> k) | (u << (32-k))) & 0xffffffff,
        -8192, bin(x).count("1"), x ^ (1 << 63), x & ((1 << 63) - 1),
    ):
        yield value & MASK
    for value in (a+b, a-b, float(a)*b, min(a, b), max(a, b), a*b+a, math.sqrt(abs(a))):
        yield double(value)
    yield a & MASK
    yield double(x)
    yield double(struct.unpack("<f", struct.pack("<f", a))[0])
    octets = x.to_bytes(8, "little")
    for lane in (2, 4):
        yield int.from_bytes(b"".join(octets[j:j+lane][::-1] for j in range(0, 8, lane)), "little")
    yield double(min(a, b))
    yield double(max(a, b))
    yield max(0, a)
    half = a / 2
    yield double(half)
    for rounded in (round(half), math.ceil(half), math.floor(half), math.trunc(half),
                    math.floor(abs(half) + 0.5)):
        yield double(math.copysign(rounded, half))
    yield (8 if a < b else 6 if a == b else 2) << 28
    yield nzcv(x & (y >> 3))
    yield nzcv(x & ~ror)
    yield add_flags(x, (b << 4) & MASK, 0)
    yield add_flags(x, ~((y & 255) << 1) & MASK, 1)
    yield add_flags(x, y, carry)
    yield add_flags(x, ~y & MASK, carry)
    # Each exchange starts from the same full-width X0 sentinel.
    for i in range(4):
        width = 8 << i
        mask = (1 << width) - 1
        old, val = x & mask, y & mask
        yield old
        yield 1  # CLREX invalidates the exclusive reservation.
        yield x
        yield old  # LDAR before the first CAS overwrites its register.
        yield old
        yield (x & ~mask) | val
        yield val
        # The second comparison succeeds exactly when the low fields match.
        yield (x & ~mask) | (old ^ 1 if old == val else val)
        mx = max(signed(x, width), signed(y, width))
        mn = min(signed(x, width), signed(y, width))
        for new in (old+val, old & ~val, old ^ val, old | val, mx, mn, max(old, val), min(old, val), val):
            yield old
            yield (x & ~mask) | (new & mask)


def emit_body(emit, store):
    def result(asm, word):
        emit(asm, word)
        store()

    for asm, word in (
        ("mul x9, x0, x1", 0x9b017c09), ("madd x9, x0, x1, x0", 0x9b010009),
        ("msub x9, x0, x1, x0", 0x9b018009), ("smull x9, w0, w1", 0x9b217c09),
        ("umull x9, w0, w1", 0x9ba17c09), ("smulh x9, x0, x1", 0x9b417c09),
        ("umulh x9, x0, x1", 0x9bc17c09), ("rbit x9, x0", 0xdac00009),
        ("rev x9, x0", 0xdac00c09), ("rev w9, w0", 0x5ac00809),
        ("rev16 w9, w0", 0x5ac00409), ("clz x9, x0", 0xdac01009),
        ("mvn x9, x0", 0xaa2003e9), ("and x9, x0, x1, lsl #3", 0x8a010c09),
        ("orr x9, x0, x1, lsr #31", 0xaa417c09), ("eor x9, x0, x1, asr #63", 0xca81fc09),
        ("bic x9, x0, x1, ror #17", 0x8ae14409), ("orn x9, x0, x1, ror #17", 0xaae14409),
        ("eon x9, x0, x1, ror #17", 0xcae14409), ("add x9, x0, w1, sxtw #4", 0x8b21d009),
        ("sub x9, x0, w1, uxtb #1", 0xcb210409), ("adc x9, x0, x1", 0x9a010009),
        ("sbc x9, x0, x1", 0xda010009), ("lsl w9, w0, w1", 0x1ac12009),
        ("lsr w9, w0, w1", 0x1ac12409), ("asr w9, w0, w1", 0x1ac12809),
        ("ror w9, w0, w1", 0x1ac12c09),
    ):
        result(asm, word)
    # A page-aligned, sub-4 KiB probe keeps both PCs on one page.
    emit("adrp x9, #-4096", 0xf0ffffe9)
    emit("adrp x10, #4096", 0xb000000a)
    result("sub x9, x9, x10", 0xcb0a0129)
    emit("fmov d0, x0", 0x9e670000)
    emit("cnt v2.8b, v0.8b", 0x0e205802)
    emit("addv b2, v2.8b", 0x0e31b842)
    result("umov w9, v2.b[0]", 0x0e013c49)

    def scalar(asm, word):
        emit(asm, word)
        result("fmov x9, d2", 0x9e660049)

    scalar("fneg d2, d0", 0x1e614002)
    scalar("fabs d2, d0", 0x1e60c002)
    emit("scvtf d0, w0", 0x1e620000)
    emit("scvtf d1, w1", 0x1e620021)
    for op, word in (("fadd", 0x1e612802), ("fsub", 0x1e613802), ("fmul", 0x1e610802),
                     ("fmin", 0x1e615802), ("fmax", 0x1e614802)):
        scalar(f"{op} d2, d0, d1", word)
    scalar("fmadd d2, d0, d1, d0", 0x1f410002)
    emit("fabs d2, d0", 0x1e60c002)
    scalar("fsqrt d2, d2", 0x1e61c042)
    result("fcvtzs x9, d0", 0x9e780009)
    scalar("ucvtf d2, x0", 0x9e630002)
    emit("fcvt s2, d0", 0x1e624002)
    scalar("fcvt d2, s2", 0x1e22c042)
    result("rev16 x9, x0", 0xdac00409)
    result("rev32 x9, x0", 0xdac00809)
    scalar("fminnm d2, d0, d1", 0x1e617802)
    scalar("fmaxnm d2, d0, d1", 0x1e616802)
    result("fcvtzu x9, d0", 0x9e790009)
    emit("mov x9, #2", 0xd2800049)
    emit("scvtf d4, x9", 0x9e620124)
    emit("fdiv d3, d0, d4", 0x1e641803)
    result("fmov x9, d3", 0x9e660069)
    for mode, word in (("n", 0x1e644062), ("p", 0x1e64c062), ("m", 0x1e654062),
                       ("z", 0x1e65c062), ("a", 0x1e664062)):
        scalar(f"frint{mode} d2, d3", word)
    for asm, word in (
        ("fcmp d0, d1", 0x1e612000),
        ("ands x9, x0, x1, lsr #3", 0xea410c09), ("bics x9, x0, x1, ror #17", 0xeae14409),
        ("adds x9, x0, w1, sxtw #4", 0xab21d009), ("subs x9, x0, w1, uxtb #1", 0xeb210409),
        ("adcs x9, x0, x1", 0xba010009), ("sbcs x9, x0, x1", 0xfa010009),
    ):
        emit(asm, word)
        result("mrs x9, nzcv", 0xd53b4209)
        emit("msr nzcv, x3", 0xd51b4203)
    emit("add x11, x2, #3584", 0x9138004b)
    # Flip a bit in every supported width. A lost STLR or LDAR leaves
    # the wrong value in memory or X9, even when X0 and X1 are equal.
    emit("movz x13, #1", 0xd280002d)
    emit("eor x13, x0, x13", 0xca0d000d)
    for size, suffix in enumerate(("b", "h", "", "")):
        r = "x" if size == 3 else "w"
        base = (size << 30) | (11 << 5)
        emit("str x13, [x11]", 0xf900016d)
        emit(f"stlr{suffix} {r}0, [x11]", base | 0x089ffc00)
        emit("dmb ish", 0xd5033bbf)
        emit(f"ldaxr{suffix} {r}9, [x11]", base | 0x085ffc09)
        emit("clrex", 0xd5033f5f)
        emit(f"stlxr{suffix} w10, {r}1, [x11]", base | 0x080afc01)
        store()
        store(10)
        result("ldr x9, [x11]", 0xf9400169)
        emit("mov x9, x13", 0xaa0d03e9)
        result(f"ldar{suffix} {r}9, [x11]", base | 0x08dffc09)
        result(f"casal{suffix} {r}9, {r}1, [x11]", base | 0x08e9fc01)
        result("ldr x9, [x11]", 0xf9400169)
        emit("mov x9, x0", 0xaa0003e9)
        result(f"casal{suffix} {r}9, {r}13, [x11]", base | 0x08e9fc0d)
        result("ldr x9, [x11]", 0xf9400169)
        for j, op in enumerate(LSE):
            # Alternate registers so a missing old-value write cannot
            # silently reuse the previous operation's identical result.
            old, new = (10, 9) if j % 2 == 0 else (9, 10)
            emit("str x0, [x11]", 0xf9000160)
            emit(f"{op}al{suffix} {r}1, {r}{old}, [x11]", base | 0x38e10000 | (j << 12) | old)
            emit(f"ldr x{new}, [x11]", 0xf9400160 | new)
            store(old, new)
