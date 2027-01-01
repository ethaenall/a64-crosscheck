# SPDX-License-Identifier: Apache-2.0
"""Assemble one fixed, bounded probe. Validate every linked word before execution."""
from __future__ import annotations

import random
import re
import struct
import subprocess

from . import scalars, wave3

SKIPPED = 1 + scalars.SKIPPED

MASK = (1 << 64) - 1
HIGH = 1 << 63
EDGES = (0, 1, 2, 3, 63, 64, 65, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff,
         0x7fffffff, 0x80000000, 0xffffffff, HIGH - 1, HIGH, HIGH + 1, MASK - 2, MASK - 1, MASK)
DELTAS = (-(1 << 20), -4097, -4, -3, -2, -1, 0, 1, 2, 3, 4095, (1 << 20) - 1)
SHIFTS = (0, 1, 7, 8, 15, 16, 31, 32, 33, 62, 63)
FIELDS = ((0, 7), (0, 15), (0, 31), (0, 63), (1, 1), (7, 15), (33, 62),
          (63, 63), (63, 0), (8, 7), (48, 7), (32, 15), (1, 0))


def inputs():
    rng = random.Random(0xD63F)
    pairs = [(x, y) for x in EDGES for y in EDGES]
    pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(1024))
    return [(x, y, i % 16) for i, (x, y) in enumerate(pairs)]


def signed(x, width=64):
    sign = 1 << (width - 1)
    return (x ^ sign) - sign


def expected(x, y, flags=0):
    # The two BLRs return to the next word, BR keeps the last link.
    yield from (0, 0, 0, y)
    for delta in DELTAS:
        yield delta & MASK
    yield x // y if y else 0
    yield x % y if y else x
    a, b = signed(x), signed(y)
    q = abs(a) // abs(b) if b else 0
    if (a < 0) != (b < 0):
        q = -q
    yield q & MASK
    yield (a - q * b) & MASK
    k = y & 63
    yield (x << k) & MASK
    yield x >> k
    yield (a >> k) & MASK
    yield ((x >> k) | (x << (64 - k))) & MASK
    for k in SHIFTS:
        yield (x << k) & MASK
        yield x >> k
        yield (a >> k) & MASK
    for r, last in FIELDS:
        # Rotate the low (last+1) bits, then clip above the destination field.
        source = x & ((1 << (last + 1)) - 1)
        width = ((last - r) % 64) + 1
        low = ((source >> r) | (source << (64 - r))) & ((1 << width) - 1)
        yield low
        yield signed(low, width) & MASK
    yield from scalars.expected(x, y, flags)
    yield from wave3.expected(x, y, flags)


def adr(rd, delta):
    if (type(rd) is not int or type(delta) is not int or
            not 0 <= rd < 32 or not -(1 << 20) <= delta < 1 << 20):
        raise ValueError("invalid ADR register or displacement")
    return 0x10000000 | ((delta & 3) << 29) | (((delta >> 2) & 0x7ffff) << 5) | rd


def program():
    """Bounded assembly, with independent words for the signed image check."""
    code = []
    count = 0
    next_pair = None

    def emit(asm, word):
        code.append((asm, word))

    def store(reg=9, second=None):
        nonlocal count, next_pair
        if second is None:
            emit(f"str x{reg}, [x2, #{8 * count}]", 0xf9000040 | (count << 10) | reg)
            count += 1
            return
        # Keep the probe on one 4 KiB page. Each STP records the old
        # register value and the full memory word after an atomic update.
        if count != next_pair:
            emit(f"add x12, x2, #{8 * count}", 0x9100004c | (8 * count << 10))
        emit(f"stp x{reg}, x{second}, [x12], #16", 0xa8810180 | (second << 10) | reg)
        count += 2
        next_pair = count

    emit("msr nzcv, x3", 0xd51b4203)
    emit("stp x29, x30, [sp, #-16]!", 0xa9bf7bfd)
    emit("mov x29, sp", 0x910003fd)
    for rn in (16, 30):
        emit(f"adr x{rn}, #12", adr(rn, 12))
        emit(f"blr x{rn}", 0xd63f0000 | (rn << 5))
        emit("b #12", 0x14000003)
        emit("mov x9, x30", 0xaa1e03e9)
        emit("ret", 0xd65f03c0)
        emit("adr x10, #-12", adr(10, -12))
        emit("sub x9, x9, x10", 0xcb0a0129)
        store()
    emit("adr x16, #12", adr(16, 12))
    emit("br x16", 0xd61f0200)
    emit("mov x30, xzr", 0xaa1f03fe)  # Must be skipped.
    emit("sub x9, x30, x10", 0xcb0a03c9)
    store()
    emit("str x1, [x2, #32760]", 0xf93ffc41)
    emit("ldr x9, [x2, #32760]", 0xf97ffc49)
    store()
    for delta in DELTAS:
        emit(f"adr x9, #{delta}", adr(9, delta))
        emit("adr x10, #-4", adr(10, -4))
        emit("sub x9, x9, x10", 0xcb0a0129)
        store()
    for name, subop in (("udiv", 2), ("sdiv", 3), ("lslv", 8), ("lsrv", 9),
                        ("asrv", 10), ("rorv", 11)):
        emit(f"{name} x9, x0, x1", 0x9ac10009 | (subop << 10))
        store()
        if subop in (2, 3):
            emit("msub x10, x9, x1, x0", 0x9b01812a)
            store(10)
    for k in SHIFTS:
        if k:
            emit(f"lsl x9, x0, #{k}", 0xd3400009 | ((64 - k) << 16) | ((63 - k) << 10))
        else:
            emit("mov x9, x0", 0xaa0003e9)
        store()
        for name, base in (("lsr", 0xd340fc09), ("asr", 0x9340fc09)):
            emit(f"{name} x9, x0, #{k}", base | (k << 16))
            store()
    for r, last in FIELDS:
        for name, base in (("ubfm", 0xd3400009), ("sbfm", 0x93400009)):
            emit(f"{name} x9, x0, #{r}, #{last}", base | (r << 16) | (last << 10))
            store()
    scalars.emit_body(emit, store)
    wave3.emit_body(emit, store)
    emit("mov sp, x29", 0x910003bf)
    emit("ldp x29, x30, [sp], #16", 0xa8c17bfd)
    emit("mrs x0, nzcv", 0xd53b4200)
    emit("ret", 0xd65f03c0)
    if count != len(tuple(expected(0, 0))) or count * 8 > 3584 - 512:
        raise ValueError("inconsistent result layout")
    return code, count


MAIN = """#include <stdint.h>
#include <stdio.h>
extern uint64_t probe(uint64_t, uint64_t, uint64_t *, uint64_t);
int main(void) {
    uint64_t args[3], out[4096];
    while (fread(args, sizeof args, 1, stdin) == 1) {
        for (size_t i = 0; i < 4096; ++i) out[i] = ~args[1];
        uint64_t flags = probe(args[0], args[1], out, args[2] << 28);
        if (flags != (args[2] << 28) || out[4095] != args[1]) return 2;
        if (fwrite(out, sizeof *out, COUNT, stdout) != COUNT) return 3;
    }
    return ferror(stdin) || fflush(stdout);
}
"""


def validate(rows, count, data):
    size = count * 8
    if not rows or count != len(tuple(expected(0, 0))) or len(data) != len(rows) * size:
        raise ValueError("wrong integer probe result count")
    for i, (x, y, flags) in enumerate(rows):
        actual = struct.unpack_from(f"<{count}Q", data, size * i)
        want = tuple(expected(x, y, flags))
        if actual != want:
            j = next(j for j in range(count) if actual[j] != want[j])
            raise ValueError(f"case {i}, result {j}, x={x:#x} y={y:#x} flags={flags}: "
                             f"expected {want[j]:#x}, got {actual[j]:#x}")


def verify(work):
    from reader.macho import adr_target, adrp_target, checked_words, conditional_target, text_segment

    work.mkdir()
    code, count = program()
    (work / "probe.s").write_text(".text\n.p2align 12\n.globl _probe\n_probe:\n" +
                                  "".join(f"  {asm}\n" for asm, _ in code), encoding="ascii")
    (work / "main.c").write_text(MAIN, encoding="ascii")
    binary = work / "integers"
    subprocess.run(["/usr/bin/cc", "-arch", "arm64", "-Wall", "-Wextra", "-Werror",
                    "-O2", f"-DCOUNT={count}", "probe.s", "main.c", "-o", binary],
                   cwd=work, check=True, timeout=90)
    base, text = text_segment(binary)
    symbols = subprocess.check_output(["/usr/bin/nm", binary], text=True, timeout=15)
    addr, = re.findall(r"^([0-9a-fA-F]+) T _probe$", symbols, re.M)
    start = int(addr, 16)
    if start % 4096 or len(code) * 4 > 4096:
        raise ValueError("probe must fit in one aligned 4 KiB page")
    checked_words(base, text, start, [w for _, w in code])
    words = struct.unpack_from(f"<{len(code)}I", text, start - base)
    for index, ((asm, _), word) in enumerate(zip(code, words)):
        if asm.startswith(("cbz ", "cbnz ", "tbz ", "tbnz ")):
            pc = start + 4 * index
            if conditional_target(pc, word) != pc + 8:
                raise ValueError(f"wrong conditional target at {pc:#x}")
        if asm.startswith("adrp "):
            if adrp_target(start + 4 * index, word) != start + int(asm.split("#")[1]):
                raise ValueError("wrong ADRP target")
        if asm.startswith("adr "):
            pc = start + 4 * index
            if adr_target(pc, word) != pc + int(asm.split("#")[1]):
                raise ValueError(f"wrong ADR target at {pc:#x}")
    rows = inputs()
    raw = b"".join(struct.pack("<3Q", *row) for row in rows)
    data = subprocess.check_output([binary], input=raw, cwd=work, timeout=30)
    validate(rows, count, data)
    print(f"PASS Apple Silicon, {len(words)} linked words, {len(rows)} cases × {count} results "
          "and NZCV", flush=True)
    return words, rows, count, data


def _run_model(project, body, rows, count):
    payload = f"{len(rows)} {count} {len(body)-SKIPPED}\n" + " ".join(map(str, body)) + "\n"
    payload += "".join(f"{x} {y} {flags}\n" for x, y, flags in rows)
    return subprocess.run([project / ".lake/build/bin/integer-probe"],
                          input=payload.encode("ascii"), cwd=project, capture_output=True, timeout=600)


def missing_store_control(project, flavor, capture):
    """Redirect the first zero result to the next slot in Lean only."""
    words, _, count, _ = capture
    body = list(words[1:-2])
    body[body.index(0xf9000049)] ^= 1 << 10  # STR X9, [X2] → STR X9, [X2, #8]
    result = _run_model(project, body, [(0, 0, 0)], count)
    if result.returncode != 1 or b"missing store at case 0, result 0" not in result.stderr:
        raise ValueError(f"{flavor} did not diagnose missing store: {result.stderr[-1200:]!r}")
    print(f"PASS {flavor} rejected a redirected store of zero", flush=True)


def compare(project, flavor, capture):
    words, rows, count, data = capture
    # Only the outer MSR, MRS and final return belong to the native harness.
    body = words[1:-2]
    result = _run_model(project, body, rows, count)
    if result.returncode:
        raise RuntimeError(f"{flavor} probe failed: {(result.stdout + result.stderr)[-1200:]!r}")
    values = struct.iter_unpack(f"<{count}Q", data)
    reference = "".join(" ".join(map(str, row)) + "\n" for row in values)
    if result.stdout != reference.encode("ascii"):
        for i, (got, want) in enumerate(zip(result.stdout.splitlines(), reference.splitlines())):
            if got != want.encode("ascii"):
                x, y, flags = rows[i]
                raise ValueError(f"{flavor} probe mismatch at case {i}, x={x:#x} y={y:#x} flags={flags}")
        raise ValueError(f"{flavor} incomplete or noncanonical probe output")
    print(f"PASS {flavor} {len(rows)} cases, {len(body)-SKIPPED} steps per case, "
          "outputs, PC, SP, NZCV and X19–X30", flush=True)


def scalar_controls(project, flavor, capture):
    """Mutate only model input. Require the specific single-result or PC failure."""
    words, _, count, _ = capture
    # Each of the first three changes leaves the instruction count intact.
    for word, bit, x, slot, wrong in (
        (0x9a810409, 10, 0, 84, 0),           # CSINC -> CSEL
        (0x39800169, 22, 128, 175, 0xffffff80),  # LDRSB X -> W
        (0xf2a00009, 5, 0, 192, 1 << 16),     # MOVK inserts a one
    ):
        body = list(words[1:-2])
        body[body.index(word)] ^= 1 << bit
        result = _run_model(project, body, [(x, 0, 0)], count)
        want = list(expected(x, 0, 0))
        if want[slot] == wrong:
            raise ValueError("ineffective scalar control")
        want[slot] = wrong
        if result.returncode or result.stdout != (" ".join(map(str, want)) + "\n").encode():
            raise ValueError(f"{flavor} unexpected mutation response for {word:#x}")
    # Disable the skip in the first W CBZ or the bit-32 TBZ. Only one
    # branch in the complementary pair changes, so the final PC is short.
    for word, x in ((0x34000040, 1 << 32), (0xb6000040, 1)):
        body = list(words[1:-2])
        body[body.index(word)] ^= 1 << 31
        result = _run_model(project, body, [(x, 0, 0)], count)
        if result.returncode != 1 or b"wrong final state at case 0" not in result.stderr:
            raise ValueError(f"{flavor} missed branch width mutation for {word:#x}")
    print(f"PASS {flavor} five scalar single-bit controls, result slots and branch effects", flush=True)


def atomic_controls(project, flavor, capture):
    """Damage only the Lean input. Check each changed slot and every unchanged neighbor."""
    words, _, count, _ = capture
    rows = [(0x55, 0x3a, 0), (0x55, 0x7a, 0)]  # Both sides of min and max.
    clean = [list(expected(*row)) for row in rows]
    start = count - 4 * 26
    for fault in ("lost STLR", "lost LDAR", "unconditional CAS", "lost exchange results"):
        body = list(words[1:-2])
        want = [row.copy() for row in clean]
        for size in range(4):
            base = (size << 30) | (11 << 5)
            slot = start + size * 26
            if fault == "lost STLR":
                body[body.index(base | 0x089ffc00)] = 0xd503201f  # NOP
                for values in want:
                    for j in (0, 2, 3, 4):
                        values[slot + j] = 0x54
            elif fault == "lost LDAR":
                body[body.index(base | 0x08dffc09)] = 0xd503201f
                for values in want:
                    # The first CAS fails, so the second succeeds.
                    values[slot + 3:slot + 8] = [0x54, 0x55, 0x55, 0x55, 0x54]
            elif fault == "unconditional CAS":
                body[body.index(base | 0x08e9fc0d)] = base | 0x38ed8009  # SWPAL
                for values in want:
                    values[slot + 7] = 0x54
            else:
                for j in range(len(wave3.LSE)):
                    old = 10 if j % 2 == 0 else 9
                    op = base | 0x38e10000 | (j << 12) | old
                    body[body.index(op)] = op | 31  # Discard old value into ZR.
                    pos = slot + 8 + 2*j
                    for values in want:
                        # Stale register holds the exclusive status or the prior reload.
                        values[pos] = 1 if j == 0 else values[pos - 1]
                    if all(values[pos] == 0x55 for values in want):
                        raise ValueError(f"ineffective exchange control at slot {pos}")
        result = _run_model(project, body, rows, count)
        output = "".join(" ".join(map(str, values)) + "\n" for values in want).encode("ascii")
        if want == clean or result.returncode or result.stdout != output:
            raise ValueError(f"{flavor} unexpected mutation response for {fault}")

    # Move the first pair by one slot. A count-only observer would accept it.
    body = list(words[1:-2])
    first = start + 8
    index = body.index(0x9100004c | (8 * first << 10))
    body[index] += 8 << 10
    result = _run_model(project, body, rows[:1], count)
    reason = f"missing store at case 0, result {first}\n".encode("ascii")
    if result.returncode != 1 or reason not in result.stderr:
        raise ValueError(f"{flavor} missed redirected output pair: {result.stderr[-1200:]!r}")
    print(f"PASS {flavor} five atomic controls, four widths and all exchange results", flush=True)
