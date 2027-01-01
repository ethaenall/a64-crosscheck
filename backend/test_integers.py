# SPDX-License-Identifier: Apache-2.0
"""Check the independent arithmetic, image and transcript gates without running native code."""
from pathlib import Path
import struct
import sys
import unittest
from unittest.mock import patch

from oracle import integers as probe, scalars

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "compiler"))
from reader.macho import adr_target, adrp_target, checked_words, conditional_target


class IntegerTests(unittest.TestCase):
    def test_all_compare_and_test_branch_displacements(self):
        # Vary Rt too. Neither the bit index nor the register may leak into the target.
        pc = 0x200000
        for nz in range(2):
            for sf in range(2):
                base = (sf << 31) | 0x34000000 | (nz << 24)
                for delta in range(-262144, 262144):
                    word = base + (delta % 524288) * 32 + delta % 32
                    if conditional_target(pc, word) != pc + 4 * delta:
                        self.fail(f"wrong compare branch target for {word:#x}")
            for bit in range(64):
                base = (bit // 32 << 31) | 0x36000000 | (nz << 24) | (bit % 32 << 19)
                for delta in range(-8192, 8192):
                    word = base + (delta % 16384) * 32 + delta % 32
                    if conditional_target(pc, word) != pc + 4 * delta:
                        self.fail(f"wrong test branch target for {word:#x}")

    def test_adrp_signed_pages(self):
        pc = 0x100000ffc
        for pages in range(-(1 << 20), 1 << 20):
            word = probe.adr(pages & 31, pages) | 0x80000000
            if adrp_target(pc, word) != 0x100000000 + 4096 * pages:
                self.fail(f"wrong ADRP for {pages} pages")
        for pc, word in ((0, 0xf0ffffe9), (2**64 - 4, 0xb000000a),
                         (4, 0x10000000), (3, 0x90000000)):
            with self.assertRaises(ValueError):
                adrp_target(pc, word)

    def test_adr_entire_displacement_space(self):
        pc = 0x200000
        for delta in range(-(1 << 20), 1 << 20):
            word = probe.adr(delta & 31, delta)
            if adr_target(pc, word) != pc + delta or word & 31 != delta & 31:
                self.fail(f"wrong ADR for {delta} bytes")
        for rd, delta in ((-1, 0), (32, 0), (0, -(1 << 20) - 1), (31, 1 << 20),
                          (0, True), (False, 0)):
            with self.assertRaises(ValueError):
                probe.adr(rd, delta)

    def test_divide_by_zero_sign_and_overflow(self):
        base = 4 + len(probe.DELTAS)
        high, mask = probe.HIGH, probe.MASK
        for x, y, want in (
            (high, 0, (0, high, 0, high)),
            (high, mask, (0, high, high, 0)),
            (mask, high, (1, high - 1, 0, mask)),
            (7, mask - 2, (0, 7, mask - 1, 1)),
            (mask - 6, 3, ((mask - 6) // 3, (mask - 6) % 3, mask - 1, mask)),
            (high - 1, 1, (high - 1, 0, high - 1, 0)),
        ):
            self.assertEqual(tuple(probe.expected(x, y))[base:base + 4], want)

    def test_shift_counts_and_sign_extension(self):
        base = 8 + len(probe.DELTAS)
        high, mask = probe.HIGH, probe.MASK
        for y in (0, 64, high):
            self.assertEqual(tuple(probe.expected(high, y))[base:base + 4], (high,) * 4)
        self.assertEqual(tuple(probe.expected(high, mask))[base:base + 4], (0, 1, mask, 1))
        base += 4 + 3 * len(probe.SHIFTS)
        for j, bits in enumerate((8, 16, 32, 64)):
            sign = 1 << (bits - 1)
            for x in (sign - 1, sign, sign + 1, mask):
                u = x % (1 << bits)
                signed = u if u < sign else u - (1 << bits)
                values = tuple(probe.expected(x, 0))
                self.assertEqual(values[base + 2*j:base + 2*j + 2], (u, signed & mask))
        # Both signed and unsigned wrapping fields insert above zero low bits.
        j = base + 2 * probe.FIELDS.index((48, 7))
        self.assertEqual(tuple(probe.expected(128, 0))[j:j+2],
                         (0x800000, 0xffffffffff800000))

    def test_probe_schedule(self):
        rows = probe.inputs()
        self.assertEqual(len(rows), 1553)
        self.assertEqual(len({(x, y) for x, y, _ in rows}), len(rows))
        self.assertEqual(rows, probe.inputs())
        self.assertEqual({f for _, _, f in rows}, set(range(16)))
        code, count = probe.program()
        self.assertEqual((len(code), count), (1011, 377))
        self.assertLessEqual(4 * len(code), 4096)
        self.assertLessEqual(8 * count, 3584 - 512)
        self.assertEqual([w for _, w in code[:3]], [0xd51b4203, 0xa9bf7bfd, 0x910003fd])
        self.assertEqual([w for _, w in code[-3:]], [0xa8c17bfd, 0xd53b4200, 0xd65f03c0])
        self.assertEqual([w for asm, w in code if asm.startswith("blr")],
                         [0xd63f0200, 0xd63f03c0])

    def test_extended_scalar_results(self):
        # X0=0 with a negative W1 produces negative zero in FMUL.
        values = tuple(probe.expected(0, 1 << 31, 15))
        self.assertEqual(values[247], 1 << 63)
        # The W form discards the high half, REV32 X reverses within both halves.
        values = tuple(probe.expected(0x0102030405060708, 0, 0))
        self.assertEqual(values[223], 0x08070605)
        self.assertEqual(values[256], 0x0403020108070605)
        # Compare two equal numbers, then observe ADCS at unsigned overflow.
        values = tuple(probe.expected(probe.MASK, probe.MASK, 2))
        self.assertEqual(values[266], 6 << 28)
        self.assertEqual(values[271], 10 << 28)

    def test_atomic_results(self):
        # Upper bits deliberately differ. CAS compares only the addressed width.
        x, y = 0xdeadbeef12340081, 0x0102030405060081
        values = tuple(probe.expected(x, y))
        for i, bits in enumerate((8, 16, 32, 64)):
            mask = (1 << bits) - 1
            old, new = x & mask, y & mask
            updated = (x & ~mask) | new
            offset = 273 + 26*i
            got = values[offset:offset+26]
            self.assertEqual(got[:8], (old, 1, x, old, old, updated, new,
                                       x ^ 1 if bits <= 16 else updated))
            self.assertEqual(got[8::2], (old,) * 9)
            self.assertEqual(got[9], (x & ~mask) | ((old + new) & mask))
            self.assertEqual(got[-1], updated)
        # The signed maximum and unsigned minimum must keep the low 0x7f.
        byte = tuple(probe.expected(0x1280, 0x7f))[273:299]
        self.assertEqual(byte[17:25:2], (0x127f, 0x1280, 0x1280, 0x127f))

    def test_both_widths_and_bit_indices(self):
        code, _ = probe.program()
        tests = [w for asm, w in code if asm.startswith(("tbz ", "tbnz "))]
        self.assertEqual([(w >> 31) * 32 + ((w >> 19) & 31) for w in tests],
                         [b for b in scalars.BITS for _ in range(2)])
        self.assertEqual([w >> 24 & 1 for w in tests], [0, 1] * len(scalars.BITS))
        for x in (0, 1 << 31, 1 << 32, 1 << 63, probe.MASK):
            got = tuple(scalars.expected(x, 0, 0))
            self.assertEqual(got[65:69], (int(x % 2**32 != 0), int(x % 2**32 == 0),
                                           int(x != 0), int(x == 0)))
            for i, bit in enumerate(scalars.BITS):
                self.assertEqual(got[69+2*i:71+2*i], ((x >> bit) & 1, 1 - ((x >> bit) & 1)))

    def test_select_edges_and_wide_lanes(self):
        for flags in range(16):
            got = tuple(scalars.expected(123, probe.MASK, flags))
            self.assertEqual(got[:4], (123,) * 4 if flags & 4 else (probe.MASK, 0, 0, 1))
            self.assertEqual(got[56:65], (123,) * 8 + (int(bool(flags & 4)),))
            self.assertEqual(got[-22:], tuple(x for v in scalars.CONSTANTS for x in (v, v)))
        self.assertTrue({0, probe.MASK, probe.HIGH, probe.HIGH - 1} <= set(scalars.CONSTANTS))

    def test_all_linked_word_bits_checked_before_execution(self):
        code, _ = probe.program()
        words = [w for _, w in code]
        data = bytearray(struct.pack(f"<{len(words)}I", *words))
        checked_words(4096, data, 4096, words)
        for i in range(len(data)):
            for bit in range(8):
                data[i] ^= 1 << bit
                with self.assertRaisesRegex(ValueError, f"word mismatch at {4096 + (i & ~3):#x},"):
                    checked_words(4096, data, 4096, words)
                data[i] ^= 1 << bit

    def test_no_missing_extra_or_changed_results(self):
        rows = [(0, 0, 0), (probe.HIGH, probe.MASK, 15)]
        _, count = probe.program()
        data = b"".join(struct.pack(f"<{count}Q", *probe.expected(x, y, flags)) for x, y, flags in rows)
        probe.validate(rows, count, data)
        for invalid in (b"", data[:-1], data + b"\0", data[count*8:] + data[:count*8]):
            with self.assertRaises(ValueError):
                probe.validate(rows, count, invalid)
        for i in range(count):
            damaged = bytearray(data)
            damaged[8 * (count + i) + 7] ^= 128
            with self.assertRaisesRegex(ValueError, f"case 1, result {i},"):
                probe.validate(rows, count, damaged)

    @patch("oracle.integers.subprocess.run")
    def test_missing_store_control_requires_specific_failure(self, run):
        code, count = probe.program()
        words = tuple(w for _, w in code)
        capture = words, [], count, b""
        reason = b"uncaught exception: missing store at case 0, result 0\n"
        run.return_value.returncode = 1
        run.return_value.stderr = reason
        with patch("builtins.print"):
            probe.missing_store_control(Path("unused"), "open", capture)
        fields = run.call_args.kwargs["input"].splitlines()
        changed = list(map(int, fields[1].split()))
        self.assertEqual([(a, b) for a, b in zip(words[1:-2], changed) if a != b],
                         [(0xf9000049, 0xf9000449)])
        self.assertEqual(fields[2:], [b"0 0 0"])
        for status, error in ((0, reason), (-1, reason), (1, b"wrong final state")):
            run.return_value.returncode = status
            run.return_value.stderr = error
            with self.assertRaises(ValueError):
                probe.missing_store_control(Path("unused"), "open", capture)

    @patch("oracle.integers._run_model")
    def test_scalar_controls_require_the_exact_failure(self, run):
        from subprocess import CompletedProcess
        code, count = probe.program()
        capture = [w for _, w in code], [], count, b""
        failures = []
        for x, slot, wrong in ((0, 84, 0), (128, 175, 0xffffff80), (0, 192, 1 << 16)):
            values = list(probe.expected(x, 0, 0))
            values[slot] = wrong
            failures.append(CompletedProcess([], 0, (" ".join(map(str, values)) + "\n").encode()))
        failures.extend([CompletedProcess([], 1, b"", b"wrong final state at case 0")] * 2)
        run.side_effect = failures
        with patch("builtins.print"):
            probe.scalar_controls(None, "test", capture)
        for call in run.call_args_list:
            changes = [a ^ b for a, b in zip(capture[0][1:-2], call.args[1]) if a != b]
            self.assertEqual(len(changes), 1)
            self.assertEqual(changes[0] & (changes[0] - 1), 0)
        for index in range(5):
            run.side_effect = failures[:index] + [CompletedProcess([], 1, b"", b"unrelated")]
            with self.assertRaises(ValueError):
                probe.scalar_controls(None, "test", capture)

    @patch("oracle.integers._run_model")
    def test_atomic_controls_require_exact_changes(self, run):
        from subprocess import CompletedProcess
        code, count = probe.program()
        words = [w for _, w in code]
        capture = words, [], count, b""
        failures = []
        for fault in range(4):
            output = []
            for y in (0x3a, 0x7a):
                row = list(probe.expected(0x55, y))
                for at in range(273, count, 26):
                    if fault == 0:
                        row[at:at+5] = [0x54, 1, 0x54, 0x54, 0x54]
                    elif fault == 1:
                        row[at+3:at+8] = [0x54, 0x55, 0x55, 0x55, 0x54]
                    elif fault == 2:
                        row[at+7] = 0x54
                    else:
                        low, high = sorted((0x55, y))
                        row[at+8:at+26:2] = [1, 0x55+y, 0x55 & ~y, 0x55 ^ y, 0x55 | y,
                                             high, low, high, low]
                output.append(" ".join(map(str, row)) + "\n")
            failures.append(CompletedProcess([], 0, "".join(output).encode("ascii"), b""))
        failures.append(CompletedProcess([], 1, b"", b"missing store at case 0, result 281\n"))
        run.side_effect = failures
        with patch("builtins.print"):
            probe.atomic_controls(None, "test", capture)
        self.assertEqual([sum(x != y for x, y in zip(words[1:-2], call.args[1]))
                          for call in run.call_args_list], [4, 4, 4, 36, 1])
        for i in range(5):
            run.side_effect = failures[:i] + [CompletedProcess([], 1, b"", b"unrelated error")]
            with self.assertRaises(ValueError):
                probe.atomic_controls(None, "test", capture)

    @patch("oracle.integers.subprocess.run")
    def test_model_must_match_capture_exactly(self, run):
        code, count = probe.program()
        x, y = probe.HIGH, probe.MASK
        values = tuple(probe.expected(x, y, 15))
        capture = [w for _, w in code], [(x, y, 15)], count, struct.pack(f"<{count}Q", *values)
        output = (" ".join(map(str, values)) + "\n").encode()
        run.return_value.returncode = 0
        run.return_value.stdout = output
        with patch("builtins.print"):
            probe.compare(Path("unused"), "open", capture)
        fields = run.call_args.kwargs["input"].splitlines()
        self.assertEqual(list(map(int, fields[1].split())), capture[0][1:-2])
        for bad in (output[:-1], output + output, b"", output.replace(b"0 ", b"1 ", 1)):
            run.return_value.stdout = bad
            with self.assertRaises(ValueError):
                probe.compare(Path("unused"), "open", capture)
        run.return_value.returncode = 1
        run.return_value.stderr = b"failure"
        run.return_value.stdout = output
        with self.assertRaises(RuntimeError):
            probe.compare(Path("unused"), "open", capture)
