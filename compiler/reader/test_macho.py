# SPDX-License-Identifier: Apache-2.0
"""Run with python3.11 -B -m unittest discover -s reader."""
from pathlib import Path
import struct
import unittest
from unittest.mock import patch

if __package__:
    from .macho import _text_image, adr_target, branch_target, checked_words, conditional_target, text_segment
else:
    from macho import _text_image, adr_target, branch_target, checked_words, conditional_target, text_segment

VM, OFF = 0x100000000, 512
PC = VM + OFF
BL, RET = 0x94000001, 0xD65F03C0
CODE = struct.pack("<II", BL, RET)


def image(*, addr=PC, off=OFF, length=8, align=2, flags=0x80000400, prot=5,
          parent=b"__TEXT", copies=1, platform=1):
    section = struct.pack("<16s16sQQ8I", b"__text", parent, addr, length, off,
                          align, 0, 0, flags, 0, 0, 0)
    segment = struct.pack("<II16s4Q4I", 0x19, 72 + copies*80, b"__TEXT", VM, 0x4000,
                          0, OFF + len(CODE), 5, prot, copies, 0) + section * copies
    build = struct.pack("<6I", 0x32, 24, platform, 0xF0000, 0xF0000, 0)
    header = struct.pack("<8I", 0xFEEDFACF, 0x0100000C, 0, 2, 2, len(segment + build), 0, 0)
    return (header + segment + build).ljust(OFF, b"\0") + CODE


class ImageTests(unittest.TestCase):
    def test_extract(self):
        self.assertEqual(_text_image(image()), (PC, CODE))

    def test_truncation(self):
        data = image()
        for end in range(len(data)):
            with self.subTest(end=end), self.assertRaises(ValueError):
                _text_image(data[:end])

    def test_header_and_commands(self):
        # Header, first command, segment extent/count, then command after __text.
        for offset, value in ((0, 0xCAFEBABE), (4, 0x01000007), (8, 2), (12, 1),
                              (16, 1), (16, 3), (20, 0xFFFFFFFF), (36, 0), (36, 16),
                              (36, 151), (36, 184), (64, 4), (96, 9), (188, 0), (204, 1)):
            data = bytearray(image())
            struct.pack_into("<I", data, offset, value)
            with self.subTest(offset=offset, value=value), self.assertRaises(ValueError):
                _text_image(data)

    def test_section_and_platform(self):
        for args in (dict(prot=1), dict(parent=b"__DATA"), dict(copies=0), dict(copies=2),
                     dict(addr=PC+4), dict(off=OFF+4), dict(off=128, addr=VM+128),
                     dict(addr=PC-1, off=OFF-1), dict(align=1), dict(align=64),
                     dict(length=0), dict(length=7), dict(length=12), dict(flags=0),
                     dict(flags=0x80000401), dict(platform=2)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                _text_image(image(**args))

    def test_unresolved_text_relocations(self):
        for off, count in ((OFF, 1), (0, 1), (OFF, 0), (0xffffffff, 0xffffffff)):
            data = bytearray(image())
            struct.pack_into("<II", data, 32 + 72 + 56, off, count)
            with self.assertRaisesRegex(ValueError, "relocations"):
                _text_image(data)

    def test_relocation_attributes_and_file_alignment(self):
        for flags in (0x80000500, 0x80000600, 0x80000700):
            with self.assertRaisesRegex(ValueError, "relocations"):
                _text_image(image(flags=flags))
        # Shift the segment file mapping and section together so that the
        # VM address still meets the declared 16-byte alignment.
        data = bytearray(image(off=OFF + 4, align=4)) + bytes(4)
        struct.pack_into("<Q", data, 32 + 40, 4)
        with self.assertRaisesRegex(ValueError, "alignment"):
            _text_image(data)
        self.assertEqual(_text_image(image(align=4)), (PC, CODE))

    def test_failed_signature_or_changed_file(self):
        with patch("subprocess.run") as verify, patch.object(Path, "read_bytes") as read:
            read.return_value = image()
            verify.return_value.returncode = 1
            with self.assertRaisesRegex(ValueError, "signature"):
                text_segment(Path(__file__))
            verify.return_value.returncode = 0
            read.side_effect = [image(), image()[:-1]]
            with self.assertRaisesRegex(ValueError, "changed"):
                text_segment(Path(__file__))


class WordTests(unittest.TestCase):
    def test_exact_words(self):
        checked_words(PC, CODE, PC, [BL, RET])
        checked_words(PC, CODE, PC + 4, [RET])
        with self.assertRaisesRegex(ValueError, "0x100000204"):
            checked_words(PC, CODE, PC, [BL, BL])
        with self.assertRaises(ValueError):
            checked_words(PC, CODE, PC, [RET])

    def test_invalid_blocks(self):
        for addr, words in ((PC-4, [RET]), (PC+1, [BL]), (PC+4, [RET, BL]), (PC+8, [RET]),
                            (PC, []), (PC, [-1]), (PC, [1 << 32]), (PC, [True])):
            with self.subTest(addr=addr, words=words), self.assertRaises(ValueError):
                checked_words(PC, CODE, addr, words)
        for base, text in ((-4, CODE), (PC+1, CODE), (2**64-4, CODE), (PC, CODE[:-1])):
            with self.subTest(base=base), self.assertRaises(ValueError):
                checked_words(base, text, base, [BL])

    def test_bl(self):
        for word, delta in ((0x94000000, 0), (BL, 4), (0x97FFFFFF, -4),
                            (0x96000000, -(1 << 27)), (0x95FFFFFF, (1 << 27)-4)):
            self.assertEqual(branch_target(PC, word), PC + delta)

    def test_invalid_bl(self):
        for pc, word in ((PC, 0x14000001), (PC, 0xD63F0000), (PC, BL + (1 << 32)),
                         (PC+1, BL), (0, 0x97FFFFFF), (2**64-4, BL)):
            with self.subTest(pc=pc, word=word), self.assertRaises(ValueError):
                branch_target(pc, word)

    def test_compare_and_test_targets(self):
        for base in (0x34000000, 0x35000000, 0xb4000000, 0xb5000000,
                     0x36000000, 0x37000000, 0xb6000000, 0xb7000000):
            limit = 8192 if base & (1 << 25) else 262144
            for delta in (-limit, -1, 0, 1, limit - 1):
                word = base | (delta % (2 * limit)) << 5 | 31
                if limit == 8192:
                    word |= 31 << 19
                self.assertEqual(conditional_target(PC, word), PC + delta * 4)
        for pc, word in ((PC + 1, 0xb4000000), (0, 0xb4800000), (2**64-4, 0x36000020),
                         (PC, 0x54000000), (PC, -1), (PC, 0x134000000), (PC, True)):
            with self.assertRaises(ValueError):
                conditional_target(pc, word)

    def test_adr_byte_targets_and_limits(self):
        for word, delta in ((0x10000000, 0), (0x30000000, 1), (0x50000000, 2),
                            (0x70000000, 3), (0x10000020, 4), (0x70ffffff, -1),
                            (0x10ffffe0, -4), (0x10800000, -(1 << 20)),
                            (0x707fffe0, (1 << 20) - 1)):
            self.assertEqual(adr_target(PC, word), PC + delta)
        self.assertEqual(adr_target(2**64 - 4, 0x70000000), 2**64 - 1)
        self.assertEqual(adr_target(4, 0x10ffffe0), 0)
        for pc, word in ((PC + 1, 0x10000000), (0, 0x70ffffff), (2**64 - 4, 0x10000020),
                         (PC, 0x90000000), (PC, 0x110000000), (PC, -1), (PC, True)):
            with self.subTest(pc=pc, word=word), self.assertRaises(ValueError):
                adr_target(pc, word)

    def test_each_adr_bit(self):
        for bit in range(32):
            word = 0x10000000 ^ (1 << bit)
            if bit in (24, 25, 26, 27, 28, 31):
                with self.assertRaises(ValueError):
                    adr_target(PC, word)
            elif bit < 5:
                self.assertEqual(adr_target(PC, word), PC)
            else:
                amount = bit - 29 if bit >= 29 else bit - 3
                self.assertEqual(adr_target(PC, word), PC + (-1 if bit == 23 else 1) * (1 << amount))

    def test_each_bl_bit(self):
        for bit in range(32):
            word = 0x94000000 ^ (1 << bit)
            if bit >= 26:
                with self.assertRaises(ValueError):
                    branch_target(PC, word)
            else:
                self.assertEqual(branch_target(PC, word), PC + (-4 if bit == 25 else 4) * (1 << bit))


if __name__ == "__main__":
    unittest.main()
