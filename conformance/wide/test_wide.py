# SPDX-License-Identifier: Apache-2.0
"""Offline tests for compiler pinning, capture integrity and proof controls."""
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import image
import run
import verify


class Compiler(unittest.TestCase):
    def test_approved_artifacts(self):
        self.assertEqual(len(image.COMPILERS), 4)
        for name, length in (("compiler", 64), ("revision", 40), ("built_revision", 40)):
            values = {p[name] for p in image.COMPILERS}
            self.assertEqual(len(values), len(image.COMPILERS))
            for value in values:
                self.assertRegex(value, rf"^[0-9a-f]{{{length}}}$")
        for pin in image.COMPILERS:
            self.assertIn(pin["eftype"], image.STUB)
            self.assertGreater(pin["workflow"], 0)
            offsets = [int(s, 16) for s in pin["offsets"]]
            self.assertEqual(sorted((i + 92) % 8 for i in offsets), [0, 4])
            self.assertLessEqual(offsets[0] + 340, offsets[1])

    def test_linked_tables(self):
        older, current = [image.suffix(n) for n in (1103, 134)]
        self.assertEqual([i for i, pair in enumerate(zip(older, current)) if pair[0] != pair[1]], [178, 179])
        for n, tail in ((1103, older), (134, current)):
            self.assertEqual(len(tail), 268)
            self.assertEqual(struct.unpack_from("<108H", tail, 20), image.reference(n))
            self.assertEqual(image.reference(n)[79], n)
            self.assertEqual(image.reference(n)[107], 1131)
        with self.assertRaises(ValueError):
            image.suffix(0)

    def test_source_and_bytes_are_independent(self):
        with patch.object(image, "REFERENCE", (1,) + image.REFERENCE[1:]):
            with self.assertRaisesRegex(ValueError, "reference"):
                image.suffix(134)
        with patch.object(image, "LINKED", (0,) + image.LINKED[1:]):
            with self.assertRaisesRegex(ValueError, "linked compiler"):
                image.suffix(134)

    def test_unknown_binary(self):
        with self.assertRaisesRegex(ValueError, "reviewed compiler"):
            image.check_compiler(b"untrusted")

    def test_both_offsets_and_entire_stub(self):
        stub = bytes(72) + image.suffix(134)
        data = bytearray(stub + stub)
        def check(offsets):
            pin = dict(compiler=sha256(data).hexdigest(), eftype=134, offsets=offsets)
            with patch.object(image, "COMPILERS", [pin]), patch.dict(image.STUB, {134: sha256(stub).hexdigest()}):
                return image.check_compiler(data)
        valid = ["0x0", "0x154"]
        self.assertEqual(check(valid)["eftype"], 134)
        for bad in (["0", "0"], ["0"], ["-8", "0x154"], ["0", "4"], ["0", "0x158"]):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "two distinct"):
                check(bad)
        for pos in (0, 72, 250, 339, 340, 412, 590, 679):
            data[pos] ^= 1
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, "unexpected write stub"):
                check(valid)
            data[pos] ^= 1


class Capture(unittest.TestCase):
    def test_actual_clean_and_control_words(self):
        for eftype in image.STUB:
            good = run.expected_body(eftype, "clean")
            self.assertEqual(good, image.suffix(eftype)[4:-8])
            self.assertEqual(len(good), 256)
            for variant, changed in (("early", [4]), ("narrow", [243]), ("stale", [174, 175]), ("offset", [249])):
                other = run.expected_body(eftype, variant)
                self.assertEqual([i for i, b in enumerate(good) if b != other[i]], changed)
        with self.assertRaises(ValueError):
            run.expected_body(134, "other")

    def test_bypass_and_overflow(self):
        m = image.reference(134)
        self.assertEqual(run.expected(79, m), (2**64 - 134, 0x80000000, 158))
        self.assertEqual(run.expected(107, m), (2**64 - 1131, 0x60000000, 214))
        self.assertEqual(run.expected(108, m), (2**64 - 1132, 0x20000000, run.SENTINEL))
        self.assertEqual(run.expected(2**64 - 1, m), (2**64 - 1023, 0xa0000000, run.SENTINEL))

    def test_updating_only_x9_catches_the_boundary_fault(self):
        m = image.reference(134)
        x0, flags, _ = run.expected(107, m)
        data = struct.pack("<3Q", x0, flags, run.SENTINEL)
        self.assertEqual(run.check_rows([107], data, m, "early"), dict(x0=0, nzcv=0, x9=1))
        with self.assertRaisesRegex(ValueError, "107"):
            run.check_rows([107], data, m, "clean")
        with self.assertRaisesRegex(ValueError, "107"):
            run.check_rows([107], struct.pack("<3Q", x0, flags, 214), m, "early")

    def test_all_fields_and_lengths(self):
        m = image.reference(134)
        good = struct.pack("<3Q", *run.expected(108, m))
        for bad in (good[:-1], good + good):
            with self.assertRaisesRegex(ValueError, "length"):
                run.check_rows([108], bad, m, "clean")
        for i in (0, 8, 16):
            bad = bytearray(good)
            bad[i] ^= 1
            with self.assertRaisesRegex(ValueError, "108"):
                run.check_rows([108], bad, m, "clean")
        with self.assertRaisesRegex(ValueError, "no observable"):
            run.check_rows([108], good, m, "early")

    def test_unexpected_bytes_are_never_executed(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(run, "run") as command:
            for image_result in ((4, run.expected_body(134, "clean")), (0, bytes(256))):
                with patch.object(run, "read_body", return_value=image_result):
                    with self.assertRaisesRegex(ValueError, "unexpected clean image"):
                        run.capture(Path(tmp), 134, 0, "clean", [107])
            self.assertEqual([call.args[0] for call in command.call_args_list],
                             ["/usr/bin/cc", "/usr/bin/codesign"] * 2)


class Kernel(unittest.TestCase):
    def test_only_semantic_rejection_counts(self):
        failure = "Fault.lean:9:3: error: Tactic `decide` proved that the proposition\n  p\nis false\n"
        def result(status, text):
            return subprocess.CompletedProcess(["lean"], status, text)
        self.assertTrue(verify.rejected(result(1, failure), 9))
        self.assertFalse(verify.rejected(result(1, failure), 8))
        for code, output in ((0, failure), (1, "error: missing import"), (2, failure),
                             (1, "error: bad flag\n" + failure), (1, failure + "another error")):
            self.assertFalse(verify.rejected(result(code, output), 9))

    def test_axioms(self):
        good = "'Current.measured_return' depends on axioms: [propext, Classical.choice, Quot.sound]"
        verify.audit(good, ["Current.measured_return"])
        for report in ("", good + "\n" + good, good.replace("Quot.sound", "sorryAx")):
            with self.assertRaises(ValueError):
                verify.audit(report, ["Current.measured_return"])

    def test_model_source_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "A64").mkdir()
            (path / "A64/State.lean").write_text("-- stale")
            with self.assertRaisesRegex(ValueError, "source mismatch"):
                verify.model_copy(path, path / "checked")

    def test_twelve_distinct_controls(self):
        cases = list(verify.faults(image.suffix(134), image.reference(134)))
        self.assertEqual(len(cases), 12)
        self.assertEqual(len({(data, rows) for _, data, rows in cases}), 12)
        self.assertTrue(all(data != image.suffix(134) or rows != image.reference(134) for _, data, rows in cases))


class Replay(unittest.TestCase):
    values = [67, 79, 107, 108]

    def trace(self):
        """A small fixture, including every control, independent of Lean."""
        for n in (1103, 134):
            for alignment in (0, 4):
                for variant in run.VARIANTS:
                    body = run.expected_body(n, variant)
                    yield " ".join(map(str, ("image", n, alignment, variant, *body)))
                    for x in self.values:
                        lookup = x < 107 or (x == 107 and variant != "early")
                        if lookup:
                            offset = 16 + 2 * x
                            value = body[offset] if variant == "narrow" else struct.unpack_from("<H", body, offset)[0]
                        else:
                            value = x + (1025 if variant == "offset" else 1024)
                        fields = (x, 9 if lookup else 4, 2**64 - value, run.comparison_flags(x),
                                  2 * x if lookup else run.SENTINEL)
                        yield " ".join(map(str, fields))

    def test_exact_inventory(self):
        result = verify.model_report(self.trace(), self.values)
        self.assertEqual(len(result), 20)
        self.assertEqual(result[0]["differing_fields"], dict(x0=0, nzcv=0, x9=0))
        self.assertEqual(result[1]["differing_fields"], dict(x0=0, nzcv=0, x9=1))

    def test_bad_image_missing_duplicate_and_reordered_data(self):
        lines = list(self.trace())
        for seq in (lines[5:], lines[:-1], lines + lines[:5], lines[:2] + lines[1:],
                    lines[:1] + lines[2:4] + [lines[1]] + lines[4:]):
            with self.assertRaises(ValueError):
                verify.model_report(seq, self.values)
        for i, field in [(0, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4)]:
            copy = lines.copy()
            row = lines[i].split()
            row[field] = str(int(row[field]) ^ 1)
            copy[i] = " ".join(row)
            with self.subTest(i=i, field=field), self.assertRaises(ValueError):
                verify.model_report(copy, self.values)

    def test_report_types_and_duplicate_fields(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "observations.json"
            output.write_text('[{"cases": 1}]')
            run.compare_reports([{"cases": 1}], output)
            for bad in ('[]', '[{"cases": true}]', '[{"cases": 1.0}]', '[{"cases": 0, "cases": 1}]'):
                output.write_text(bad)
                with self.assertRaises(ValueError):
                    run.compare_reports([{"cases": 1}], output)
