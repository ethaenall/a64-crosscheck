# SPDX-License-Identifier: Apache-2.0
"""Run with python3 -m unittest discover -s proofs from the source checkout."""
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import compare
import verify

from a64check import corpus


class PreparationTests(unittest.TestCase):
    def test_stages_only_the_recordings_the_model_tests_import(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            checkout = root / "checkout"
            model = checkout / "arm64-model"
            (model / "test/A64Test").mkdir(parents=True)
            (model / "test/A64Test/Replay.lean").touch()
            for name in ("lean-toolchain", "A64.lean"):
                (model / name).touch()
            hardware = model / "test/hardware"
            hardware.mkdir()
            (hardware / "cases.tsv").write_bytes(b"single\n")
            (hardware / "local.log").write_bytes(b"unrelated")
            for mode, source in (("old", checkout), ("new", model)):
                if mode == "new":
                    (hardware / "crosscheck.txt").write_bytes(b"calls\n")
                project = root / mode
                verify.prepare(project, source, "open")
                files = {p.name: p.read_bytes() for p in (project / "test/hardware").iterdir()}
                expected = {"cases.tsv": b"single\n"}
                if mode == "new":
                    expected["crosscheck.txt"] = b"calls\n"
                self.assertEqual(files, expected)


class AddressTests(unittest.TestCase):
    def setUp(self):
        self.batch = corpus.collect(corpus.Plan(23, 1, 1), hardware=False)
        self.image = self.batch.programs[0]

    def changed(self, *, pc=4096, sp=16384, lr=8192, ops=""):
        row = replace(self.image.trials[0], args=(0, 0, 0, sp, 777, lr))
        return replace(self.batch, programs=[replace(self.image, pc=pc, trials=[row], ops=ops)])

    def test_untagged_domain_only_on_open(self):
        for key in ("pc", "sp", "lr"):
            trial = self.changed(**{key: 2**55})
            with self.subTest(key=key):
                verify.assumptions(trial, "foundation")
                with self.assertRaises(ValueError):
                    verify.assumptions(trial, "open")

    def test_last_word_can_end_at_limit(self):
        for model, bits in (("open", 55), ("foundation", 64)):
            verify.assumptions(self.changed(pc=2**bits - 4), model)
            with self.assertRaises(ValueError):
                verify.assumptions(self.changed(pc=2**bits), model)

    def test_alignment_bounds_and_external_return(self):
        for kwargs in (dict(pc=3), dict(lr=5), dict(sp=9), dict(pc=8192),
                       dict(ops="cc", sp=16), dict(sp=2**64), dict(lr=2**64)):
            with self.subTest(**kwargs), self.assertRaises(ValueError):
                verify.assumptions(self.changed(**kwargs), "foundation")
        verify.assumptions(self.changed(ops="cc", sp=32), "open")


class TranscriptTests(unittest.TestCase):
    def test_no_partial_or_incorrect_result_can_pass(self):
        batch = corpus.collect(corpus.Plan(23, 1, 1), hardware=False)
        doc = b"P 1 3596551104\nO 1 1 0 0 1\nEND 1 1 1\n"
        self.assertEqual(compare.request(batch), b"1 1\n-\n0 0 0\n")
        self.assertEqual(compare.verify(batch, doc), (1, 1))
        for bad in (doc[:-1], doc + b"junk", doc + doc, doc.replace(b"04", b"05"),
                    doc.replace(b"O 1 1", b"O 1 2"), doc.replace(b"0 0 1", b"0 4 1"),
                    doc.replace(b"END 1 1 1", b"END 1 1 2")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                compare.verify(batch, bad)

    def test_unexpected_axioms_and_missing_results_fail(self):
        reports = "".join(f"'Mixed.{name}' depends on axioms: [propext]\n"
                          for name in verify.COMMON)
        with patch.object(verify, "run") as run:
            replay = "".join(f"replaying Mixed.{p.stem}\n" for p in
                             (verify.HERE / "Mixed").glob("*.lean"))
            with tempfile.TemporaryDirectory() as temp:
                project = Path(temp)
                shutil.copytree(verify.HERE / "Mixed", project / "test/Mixed")
                for invalid in ("", reports.replace("propext", "sorryAx"),
                                reports.replace("propext", "unverified")):
                    run.side_effect = ["", replay, invalid]
                    with self.assertRaises(ValueError):
                        verify.audit(project, "open", False)
