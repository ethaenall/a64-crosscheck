# SPDX-License-Identifier: Apache-2.0
"""Scalar probe extension. The assembler sees mnemonics, the reader checks raw words."""
MASK = 2**64 - 1
CONDS = "eq ne hs lo mi pl vs vc hi ls ge lt gt le al nv".split()
BITS = (0, 1, 7, 15, 30, 31, 32, 33, 47, 62, 63)
CONSTANTS = (0, MASK, 1 << 63, (1 << 63) - 1, 0xffff0000ffff0000, 0x0000ffff0000ffff,
             0xaaaa5555aaaa5555, *(0x8123 << shift for shift in range(0, 64, 16)))
# Each complementary branch pair skips exactly one ADD, regardless of the input.
SKIPPED = 2 + len(BITS)


def expected(x, y, flags):
    n, z, c, v = (bool(flags & bit) for bit in (8, 4, 2, 1))
    for holds in (z, not z, c, not c, n, not n, v, not v, c and not z, not c or z,
                  n == v, n != v, not z and n == v, z or n != v, True, True):
        for other in (y, y + 1, ~y, -y):
            yield x if holds else other & MASK
    yield int(z)
    for value in (x & 0xffffffff, x, *(x & (1 << i) for i in BITS)):
        yield int(value != 0)
        yield int(value == 0)
    raw = x.to_bytes(8, "little")
    for size in (1, 2, 4):
        yield int.from_bytes(raw[:size], "little")
        signed = int.from_bytes(raw[:size], "little", signed=True)
        yield signed & MASK
        if size < 4:
            yield signed & 0xffffffff
    data = bytearray(raw + y.to_bytes(8, "little"))
    data[3] = y & 0xff
    data[4:6] = raw[:2]
    data[7:9] = raw[:2]
    yield int.from_bytes(data[:8], "little")
    yield int.from_bytes(data[8:], "little")
    yield x & 0xffff
    yield from (y, 0, x, y, 0, x, y)
    for value in CONSTANTS:
        yield value
        yield value


def emit_body(emit, store):
    for index, cc in enumerate(CONDS):
        for op, base in (("csel", 0x9a810009), ("csinc", 0x9a810409),
                         ("csinv", 0xda810009), ("csneg", 0xda810409)):
            emit(f"{op} x9, x0, x1, {cc}", base | index << 12)
            store()
    emit("cset x9, eq", 0x9a9f17e9)
    emit("csneg xzr, x0, x1, ne", 0xda81141f)
    store()
    for bit in (None, -1, *BITS):
        for nz in (0, 1):
            emit("movz x9, #0", 0xd2800009)
            if bit in (None, -1):
                reg, base = ("w0", 0x34000040) if bit is None else ("x0", 0xb4000040)
                emit(f"cb{'n' if nz else ''}z {reg}, #8", base | nz << 24)
            else:
                base = 0x36000040 | (bit >> 5) << 31 | (bit & 31) << 19
                reg = "x0" if bit >= 32 else "w0"
                emit(f"tb{'n' if nz else ''}z {reg}, #{bit}, #8", base | nz << 24)
            emit("add x9, x9, #1", 0x91000529)
            store()

    # Scratch at result slots 384..385. Byte 7 straddles the two cells.
    emit("add x11, x2, #3584", 0x9138004b)
    emit("stp x0, x1, [x11]", 0xa9000560)
    for op, reg, base in (("ldrb", "w", 0x3940), ("ldrsb", "x", 0x3980),
                          ("ldrsb", "w", 0x39c0), ("ldrh", "w", 0x7940),
                          ("ldrsh", "x", 0x7980), ("ldrsh", "w", 0x79c0),
                          ("ldr", "w", 0xb940), ("ldrsw", "x", 0xb980)):
        emit(f"{op} {reg}9, [x11]", base << 16 | 0x169)
        store()
    emit("strb w1, [x11, #3]", 0x39000d61)
    emit("strh w0, [x11, #4]", 0x79000960)
    emit("sturh w0, [x11, #7]", 0x78007160)
    emit("ldp x9, x10, [x11]", 0xa9402969)
    store()
    store(10)
    emit("ldurh w9, [x11, #7]", 0x78407169)
    store()
    emit("str x1, [x11, #-256]!", 0xf8100d61)
    emit("ldr x9, [x11], #255", 0xf84ff569)
    store()
    emit("add x11, x11, #1", 0x9100056b)
    emit("add x12, x2, #3584", 0x9138004c)
    emit("sub x9, x11, x12", 0xcb0c0169)
    store()
    emit("stp x0, x1, [x11], #16", 0xa8810560)
    emit("ldp x9, x10, [x11, #-16]!", 0xa9ff2969)
    store()
    store(10)
    emit("sub x9, x11, x12", 0xcb0c0169)
    store()
    emit("stp x0, x1, [x11, #-512]", 0xa9200560)
    emit("ldp x9, x10, [x11, #-512]", 0xa9602969)
    store()
    store(10)
    for value in CONSTANTS:
        for first, base in (("movz", 0xd2800009), ("movn", 0x92800009)):
            low = (value if first == "movz" else ~value) & 0xffff
            emit(f"{first} x9, #{low}", base | low << 5)
            for j in (1, 2, 3):
                half = (value >> (16*j)) & 0xffff
                emit(f"movk x9, #{half}, lsl #{16*j}", 0xf2800009 | j << 21 | half << 5)
            store()

    # A second live 16-byte frame. BL clobbers X30 in each caller.
    emit("bl #8", 0x94000002)
    emit("b #32", 0x14000008)
    emit("stp x29, x30, [sp, #-16]!", 0xa9bf7bfd)
    emit("mov x29, sp", 0x910003fd)
    emit("bl #16", 0x94000004)
    emit("mov sp, x29", 0x910003bf)
    emit("ldp x29, x30, [sp], #16", 0xa8c17bfd)
    emit("ret", 0xd65f03c0)
    emit("ret", 0xd65f03c0)
