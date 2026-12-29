# SPDX-License-Identifier: Apache-2.0
"""Check the independent arithmetic, image and transcript gates without running native code."""
from pathlib import Path
import struct
import sys
import unittest
from unittest.mock import patch

from oracle import integers as probe

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "compiler"))
from reader.macho import adr_target, checked_words


class IntegerTests(unittest.TestCase):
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
        self.assertEqual((len(code), count), (213, 83))
        self.assertEqual([w for _, w in code[:3]], [0xd51b4203, 0xa9bf7bfd, 0x910003fd])
        self.assertEqual([w for _, w in code[-3:]], [0xa8c17bfd, 0xd53b4200, 0xd65f03c0])
        self.assertEqual([w for asm, w in code if asm.startswith("blr")],
                         [0xd63f0200, 0xd63f03c0])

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
        data = b"".join(struct.pack(f"<{count}Q", *probe.expected(x, y)) for x, y, _ in rows)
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

    @patch("oracle.integers.subprocess.run")
    def test_model_must_match_capture_exactly(self, run):
        code, count = probe.program()
        x, y = probe.HIGH, probe.MASK
        values = tuple(probe.expected(x, y))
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
