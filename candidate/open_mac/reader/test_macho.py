# SPDX-License-Identifier: Apache-2.0
"""Run with python3.11 -B -m unittest discover -s reader."""
from pathlib import Path
import struct
import unittest
from unittest.mock import patch

if __package__:
    from .macho import _text_image, branch_target, checked_words, text_segment
else:
    from macho import _text_image, branch_target, checked_words, text_segment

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


if __name__ == "__main__":
    unittest.main()
