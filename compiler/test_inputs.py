# SPDX-License-Identifier: Apache-2.0
"""Boundary checks for emitted examples and Apple silicon diagnostics."""
from dataclasses import replace
from pathlib import Path
import platform
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import choices
from build_cases import BASE, CASES, Image, extract, observations, replace_once, run_images
from hardware.native import _FUNCTIONS, _pairs, _REVIEWED, exercise


def sample():
    return [Image(name, x, y, 42 if test == abs(x - y) else 1, Path("absent"), "0" * 64,
                  (0,) * 24, _REVIEWED, 10, BASE + 0x784)
            for name, x, y, test in CASES]


class TestInputs(unittest.TestCase):
    def test_every_caller_exercised(self):
        pairs = list(_pairs())
        self.assertEqual(len(set(pairs)), 103175)
        self.assertEqual(len(set(pairs)), len(pairs))
        self.assertFalse({(a, b) for _, a, b, _ in CASES} - set(pairs))
        self.assertIn((0, (1 << 64) - 1), pairs)
        self.assertIn(((1 << 64) - 1, 0), pairs)

    def test_choice_images_are_distinct_and_pinned(self):
        images = [Image(name, a, b, 42, Path("absent"), "0" * 64, (0,) * 24,
                        _FUNCTIONS[name][0], 10, BASE + 0x784)
                  for name, a, b, _ in choices.CASES]
        text = choices.observations(images)
        for image, other in zip(images, images[::-1]):
            self.assertIn(f"theorem words_{image.name}", text)
            self.assertEqual(len(image.fn), 21)
            with self.assertRaisesRegex(ValueError, "unreviewed"):
                exercise(Path("absent"), list(other.fn), function=image.name)
            for j in range(len(image.fn)):
                body = list(image.fn)
                body[j] ^= 1
                with self.assertRaisesRegex(ValueError, "unreviewed"):
                    exercise(Path("absent"), body, function=image.name)
        for invalid in (images[::-1], images[:1], [replace(images[0], status=1), images[1]]):
            with self.assertRaisesRegex(ValueError, "wrong choice cases"):
                choices.observations(invalid)

    @patch("build_cases.digest", return_value="0" * 64)
    @patch("build_cases.subprocess.run")
    @patch("builtins.print")
    def test_report_distinguishes_callee_from_exit_status(self, output, run, _digest):
        run.return_value.returncode = 42
        run.return_value.stdout = run.return_value.stderr = b""
        run_images([replace(sample()[0], name="minimum")], min)
        self.assertIn("proved result 19, observed exit 42", output.call_args.args[0])

    @unittest.skipUnless((platform.system(), platform.machine()) == ("Darwin", "arm64"),
                         "the Mach-O harness runs on Apple silicon")
    def test_native_failure_names_the_selected_body(self):
        for name, value in (("minimum", 19), ("maximum", 61), ("distance", 42)):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp)
                with patch("hardware.native._pairs", return_value=[(19, 61)]):
                    self.assertEqual(exercise(work, list(_FUNCTIONS[name][0]), function=name), 1)
                failure = subprocess.run([work / f"check-{name}"], input=struct.pack("<QQQ", 19, 61, 99),
                                         capture_output=True, timeout=10)
                self.assertEqual(failure.returncode, 1)
                self.assertEqual(failure.stderr, f"{name}(19, 61) returned {value}, expected 99\n".encode())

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
        struct.pack_into("<26I", text, 0x784, *_REVIEWED)
        segment.return_value = BASE, text
        args = Path("absent"), "base", 19, 61, 42
        for opcode in (0, 0x140001d7, 0x940001d8):
            struct.pack_into("<I", text, 40, opcode)
            with self.assertRaises(ValueError):
                extract(*args)
        struct.pack_into("<I", text, 40, 0x940001d7)
        self.assertEqual(extract(*args).fn, _REVIEWED)
        struct.pack_into("<I", text, 44, 0x940001d6)
        with self.assertRaisesRegex(ValueError, "unexpected main layout"):
            extract(*args)


if __name__ == "__main__":
    unittest.main()
