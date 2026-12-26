# SPDX-License-Identifier: Apache-2.0
"""Boundary checks for emitted examples, without a compiler or a CPU requirement."""
from dataclasses import replace
from pathlib import Path
import re
import struct
import unittest
from unittest.mock import patch

from build_cases import BASE, CASES, Image, extract, observations, replace_once, reviewed_source
from hardware.native import _pairs, _REVIEWED, exercise


def sample():
    return [Image(name, x, y, 42 if test == abs(x - y) else 1, Path("absent"), "0" * 64,
                  (0,) * 24, _REVIEWED, 10, BASE + 0x77c)
            for name, x, y, test in CASES]


class TestInputs(unittest.TestCase):
    def test_other_build_may_only_replace_the_image_comments(self):
        pins = {name: "0" * 64 for name, *_ in CASES}
        old = reviewed_source().splitlines()
        new = reviewed_source(pins).splitlines()
        changed = [(x, y) for x, y in zip(old, new, strict=True) if x != y]
        self.assertEqual(len(changed), len(pins))
        for before, after in changed:
            self.assertTrue(re.fullmatch(r"-- \w+ Mach-O SHA-256 [0-9a-f]{64}", before))
            self.assertEqual(before[:-64] + "0" * 64, after)

    def test_missing_or_malformed_image_hashes_fail_closed(self):
        pins = {name: "0" * 64 for name, *_ in CASES}
        for invalid in [{}, {**pins, "extra": "0" * 64},
                        {**pins, "base": "0" * 64 + "\\nexample : True := trivial"},
                        {**pins, "base": "0" * 63}, {**pins, "base": None}]:
            with self.assertRaises(ValueError):
                reviewed_source(invalid)

    def test_every_caller_exercised(self):
        pairs = list(_pairs())
        self.assertEqual(len(set(pairs)), 103175)
        self.assertEqual(len(set(pairs)), len(pairs))
        self.assertFalse({(a, b) for _, a, b, _ in CASES} - set(pairs))
        self.assertIn((0, (1 << 64) - 1), pairs)
        self.assertIn(((1 << 64) - 1, 0), pairs)

    def test_body_is_fixed_before_build(self):
        for i in range(len(_REVIEWED)):
            words = list(_REVIEWED)
            words[i] ^= 1
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                exercise(Path("absent"), words)

    def test_exact_source_substitution(self):
        for pattern in ("", "wrong", "x twice x"):
            with self.assertRaises(ValueError):
                replace_once(pattern, "x", "y")

    def test_complete_manifest(self):
        images = sample()
        for invalid in (images[1:], images[::-1], images + images):
            with self.assertRaisesRegex(ValueError, "missing or reordered"):
                observations(invalid)
        with self.assertRaisesRegex(ValueError, "inconsistent callee"):
            observations([*images[:-1], replace(images[-1], fn=images[-1].fn[:-1])])

    def test_extracted_constants_are_bound(self):
        images = sample()
        original = observations(images)
        for field, value in (("main", (1,) * 24), ("sha", "f" * 64),
                             ("status", 1), ("target", BASE + 0x790), ("call", 13)):
            with self.subTest(field=field):
                changed = replace(images[0], **{field: value})
                self.assertNotEqual(original, observations([changed, *images[1:]]))

    @patch("build_cases.digest", return_value="0" * 64)
    @patch("build_cases.text_segment")
    def test_branch_must_call_fixed_body(self, segment, _digest):
        text = bytearray(4096)
        struct.pack_into("<I", text, 23 * 4, 0xd65f03c0)
        struct.pack_into("<26I", text, 0x77c, *_REVIEWED)
        segment.return_value = BASE, text
        args = Path("absent"), "base", 19, 61, 42
        for opcode in (0, 0x140001d5, 0x940001d6):
            struct.pack_into("<I", text, 40, opcode)
            with self.assertRaises(ValueError):
                extract(*args)
        struct.pack_into("<I", text, 40, 0x940001d5)
        self.assertEqual(extract(*args).fn, _REVIEWED)
        struct.pack_into("<I", text, 44, 0x940001e8)
        with self.assertRaisesRegex(ValueError, "unexpected main layout"):
            extract(*args)


if __name__ == "__main__":
    unittest.main()
