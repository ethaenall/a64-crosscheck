# SPDX-License-Identifier: Apache-2.0
"""A reducer must keep the first differing field and fail closed on broken replies."""
import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from a64check import corpus, models, reduce, spec
from a64check.__main__ import SAMPLE, main


def reply(batch, change):
    lines = [models.HEADER]
    count = steps = 0
    for i, program in enumerate(batch.programs, 1):
        for j, trial in enumerate(program.trials, 1):
            row = list(trial.want)
            change(program.ops, row)
            lines.append(" ".join(map(str, ["O", i, j, *row])))
            count += 1
            steps += row[-1]
    lines.append(f"END {len(batch.programs)} {count} {steps}")
    return ("\n".join(lines) + "\n").encode("ascii")


def skip_addition(ops, row):
    row[-1] -= ops.count("c")


class ReducerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.batch = corpus.replay(SAMPLE)

    def test_cli_reduces_a_32_frame_control_and_exports_one_request(self):
        output = io.StringIO()
        with patch.object(models, "run", side_effect=lambda _, b: reply(b, skip_addition)), \
                patch.object(models, "build"), patch.object(models, "fingerprint", return_value="a" * 64), \
                patch.object(corpus.native, "observe", side_effect=AssertionError), \
                contextlib.redirect_stdout(output):
            status = main(["reduce", "--model", ".", "--function", "17", "--input", "1", "--json"])
        self.assertEqual(status, 0)
        report = json.loads(output.getvalue())
        self.assertEqual((report["function"], report["input"], report["field"]), (17, 1, "steps"))
        self.assertEqual(report["corpus_sha256"], self.batch.summary()["corpus_sha256"])
        self.assertEqual(report["original"]["words"], 193)
        self.assertEqual(report["reduced"], dict(operations="c", words=7, expected=7, actual=6))
        self.assertEqual(report["reader_input"],
                         "A64CHECK 1\nP 1 4194304 " + " ".join(map(str, spec.encode("c"))) +
                         "\nI 0 0 0 8388608 8388864 2097152\n")

    def test_wrong_field_does_not_count(self):
        def change(ops, row):
            if "c" in ops and "e" in ops:
                row[2] ^= 4
            else:
                row[0] ^= 1
        with patch.object(models, "run", side_effect=lambda _, b: reply(b, change)):
            report = reduce.minimize(None, self.batch, 25)
        self.assertEqual(report["field"], "nzcv")
        self.assertEqual(report["reduced"]["operations"], "ce")

    def test_wrong_trailer_after_real_mismatch_and_out_of_range_rows(self):
        bad = reply(self.batch, skip_addition)
        for output in (bad + b"extra", bad.rsplit(b"END", 1)[0], bad.replace(b"END 32", b"END 99"),
                       bad.replace(b"O 32 32 ", b"O 32 31 "),
                       bad.replace(b"O 1 1 0 ", b"O 1 1 18446744073709551616 "),
                       bad.replace(b"O 1 1 0 0 0 ", b"O 1 1 0 0 16 ")):
            with patch.object(models, "run", return_value=output), self.assertRaisesRegex(
                    ValueError, "wrong model totals|missing or out of order|out-of-range"):
                reduce.minimize(None, self.batch)

    def test_no_mismatch_or_failure_only_in_batch(self):
        def agree(ops, row):
            pass
        with patch.object(models, "run", side_effect=lambda _, b: reply(b, agree)):
            with self.assertRaisesRegex(ValueError, "no model mismatch"):
                reduce.minimize(None, self.batch)
        def fake(_, batch):
            return reply(batch, skip_addition if len(batch.programs) > 1 else agree)
        with patch.object(models, "run", side_effect=fake):
            with self.assertRaisesRegex(ValueError, "isolation"):
                reduce.minimize(None, self.batch)

    def test_invalid_selection_never_runs_the_reader(self):
        with patch.object(models, "run", side_effect=AssertionError):
            for pair in ((0, 1), (33, 1), (1, 0), (1, 33), (None, 1)):
                with self.assertRaises(ValueError):
                    reduce.minimize(None, self.batch, *pair)

    def test_refuse_a_transient_result_at_the_end(self):
        calls = 0

        def fake(_, batch):
            nonlocal calls
            calls += 1
            # Original batch, isolated c, empty program, isolated c again.
            def change(ops, row):
                if calls < 4:
                    skip_addition(ops, row)
            return reply(batch, change)

        with patch.object(models, "run", side_effect=fake):
            with self.assertRaisesRegex(ValueError, "did not repeat"):
                reduce.minimize(None, self.batch)
        self.assertEqual(calls, 4)

    def test_invalid_input_never_reads_the_model(self):
        with patch.object(models, "fingerprint", side_effect=AssertionError), \
                contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["reduce", "--model", ".", "--input", "1"]), 1)

    def test_changed_model_cannot_report_success(self):
        output = io.StringIO()
        with patch.object(models, "run", side_effect=lambda _, b: reply(b, skip_addition)), \
                patch.object(models, "build"), patch.object(models, "fingerprint", side_effect=["a", "b"]), \
                contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(output):
            self.assertEqual(main(["reduce", "--model", ".", "--json"]), 1)
        self.assertEqual(output.getvalue(), "")

    def test_invalid_recording_never_builds_a_model(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(models, "build", side_effect=AssertionError):
            path = Path(tmp) / "bad"
            path.write_bytes(SAMPLE.read_bytes() + b"\n")
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(main(["reduce", str(path), "--model", "."]), 1)
