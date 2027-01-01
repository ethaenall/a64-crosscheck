# SPDX-License-Identifier: Apache-2.0
"""Offline checks. Neither Lean nor a Darwin toolchain is needed here."""
from hashlib import sha256
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

import image
import run


class LinkedBytes(unittest.TestCase):
    def test_memory_recovers_reference_at_both_alignments(self):
        sites = image.images()
        self.assertEqual([s["entry"] for s in sites], [0x1000b46b4, 0x1000f9f20])
        self.assertEqual([s["table"] % 8 for s in sites], [0, 4])
        for site in sites:
            self.assertEqual(len(site["memory"]), 14)
            start = site["table"]
            self.assertEqual(len(site["expected"]), 108)
            for i, byte in enumerate(site["expected"]):
                word = site["memory"][(start + i) & ~7]
                self.assertEqual((word >> ((start + i) % 8 * 8)) & 255, byte)
            self.assertEqual(sorted(site["code"]),
                             [site["first"] + n for n in (0, 4, 8, 12, 124, 128, 132)])
            self.assertEqual(site["end"], site["first"] + 136)

    def test_bad_compiler(self):
        with self.assertRaisesRegex(ValueError, "15c09945"):
            image.check_compiler(image.BODY)

    def test_both_stubs_are_checked_even_with_a_matching_image_digest(self):
        stub = bytes(76) + image.BODY + bytes(8)
        data = bytearray(0xf9f20 + len(stub))
        for offset in (0xb46b4, 0xf9f20):
            data[offset:offset + len(stub)] = stub
        with patch.object(image, "STUB", sha256(stub).hexdigest()):
            with patch.object(image, "COMPILER", sha256(data).hexdigest()):
                image.check_compiler(data)
            for offset in (0xb46b4, 0xf9f20):
                copy = data.copy()
                copy[offset] ^= 1
                with patch.object(image, "COMPILER", sha256(copy).hexdigest()):
                    with self.assertRaisesRegex(ValueError, "write stub"):
                        image.check_compiler(copy)

    def test_corrupt_byte_oracle(self):
        with patch.object(image, "REFERENCE", bytes(108)):
            with self.assertRaisesRegex(ValueError, "byte oracle"):
                image.images()


class Capture(unittest.TestCase):
    def test_domain(self):
        values = run.inputs()
        self.assertEqual(len(set(values)), 4408)
        self.assertEqual(values, sorted(set(values)))
        self.assertEqual(values[:4096], list(range(4096)))
        self.assertEqual(values[-1], 2**64 - 1)

    def test_lookup_and_bypass(self):
        self.assertEqual(run.expected(0), (0, 0x80000000, 0))
        self.assertEqual(run.expected(60), (2**64 - 110, 0x80000000, 60))
        self.assertEqual(run.expected(104), (2**64 - 131, 0x80000000, 104))
        self.assertEqual(run.expected(107), (2**64 - 1, 0x60000000, 107))
        self.assertEqual(run.expected(108), (2**64 - 108, 0x20000000, run.SENTINEL))
        self.assertEqual(run.expected(2**64 - 1), (1, 0xa0000000, run.SENTINEL))

    def test_fault_must_change_the_right_fields(self):
        # A flag-only error at the right input used to pass every faulty variant.
        for variant, changed in run.FAULTS.items():
            if variant == "clean":
                continue
            with self.subTest(variant=variant), tempfile.TemporaryDirectory() as folder:
                output = bytearray()
                for x in changed:
                    result, flags, offset = run.expected(x)
                    output.extend(struct.pack("<QQQ", result, flags ^ 0x40000000, offset))
                with patch.object(run, "run", return_value=bytes(output)), patch.object(
                    run, "read_body", return_value=(0, run.expected_body(variant))
                ), self.assertRaisesRegex(ValueError, "wrong result"):
                    run.capture(Path(folder), 0, variant, changed)

    def test_signed_overflow_in_compare(self):
        for x in (2**63, 2**63 + 106):
            self.assertEqual(run.expected(x)[1], 0x30000000)
        self.assertEqual(run.expected(2**63 + 107)[1], 0xa0000000)

    def test_short_extra_and_duplicated_rows(self):
        row = struct.pack("<QQQ", *run.expected(107))
        for bad in (row[:-1], row + row):
            with self.assertRaisesRegex(ValueError, "length"):
                run.discrepancies([107], bad)
        self.assertEqual(run.discrepancies([107, 108], row + row), [108])

    def test_register_and_flag_mismatches(self):
        row = bytearray(struct.pack("<QQQ", *run.expected(108)))
        self.assertEqual(run.discrepancies([108], row), [])
        for offset in (0, 8, 16):
            bad = row.copy()
            bad[offset] ^= 1
            self.assertEqual(run.discrepancies([108], bad), [108])
