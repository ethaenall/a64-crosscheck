# SPDX-License-Identifier: Apache-2.0
"""Failures must survive every step from trace parsing to CLI exit status."""
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from a64check import corpus, models, spec
from a64check.__main__ import SAMPLE, main


def invoke(*args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        return main(list(map(str, args))), out.getvalue(), err.getvalue()


class CorpusTests(unittest.TestCase):
    def test_seed_prefix_is_stable(self):
        a, x = corpus.Plan(100, 32, 32).generate()
        b, y = corpus.Plan(100, 64, 64).generate()
        self.assertEqual(a, b[:32])
        self.assertEqual(x, [group[:32] for group in y[:32]])
        self.assertNotEqual(a, corpus.Plan(101, 32, 32).generate()[0])

    def test_full_schedule_and_bounds(self):
        names, groups = corpus.Plan(23, 512, 256).generate()
        self.assertEqual(len(set(names)), 512)
        self.assertEqual(set("".join(names)), set(corpus.OPS))
        self.assertEqual(max(map(len, map(spec.encode, names))), 225)
        for rows in groups:
            self.assertEqual(len(set(rows)), 256)
            self.assertEqual({row[2] for row in rows}, set(range(16)))
        for plan in ((-1, 1, 1), (2**32, 1, 1), (1, False, 1), (1, 513, 1),
                     (1, 512, 257), (1, 1, 4097), (1, 0, 1), (1, 1, 0)):
            with self.assertRaises(ValueError):
                corpus.Plan(*plan)

    def test_hardware_state_mismatches_and_incomplete_images(self):
        correct = (65536, 777, 8192, 0, 0, 65536, 777, 8192, 0)
        plan = corpus.Plan(1, 1, 1)
        def check_image(image):
            with patch.object(corpus.native, "observe", return_value=iter(image)):
                return corpus.collect(plan, hardware=True)
        valid = (4096, spec.encode(""), [correct])
        live = check_image([valid])
        self.assertEqual(live.portable(), corpus.collect(plan, hardware=False).portable())
        self.assertNotIn(b"65536", live.portable())
        self.assertNotIn(b"8192", live.portable())
        for image in ([], [valid, valid], [(4096, [], [correct])], [(4096, spec.encode(""), [])]):
            with self.assertRaises(ValueError):
                check_image(image)
        for i in range(3, 9):
            bad = list(correct)
            bad[i] += 1
            with self.assertRaisesRegex(ValueError, "mismatch in"):
                check_image([(4096, spec.encode(""), [tuple(bad)])])

    def test_partial_duplicate_wrong_or_noncanonical_recordings(self):
        good = json.loads(SAMPLE.read_bytes())
        self.assertEqual(corpus.replay(SAMPLE).plan, corpus.Plan(23, 32, 32))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "record.json"
            for part in (b"", b"{}", b"[", SAMPLE.read_bytes()[:-1], b"null", b"\xff"):
                path.write_bytes(part)
                with self.assertRaises(ValueError):
                    corpus.replay(path)
            for mode in ("word", "result", "copy", "order", "missing", "extra", "bool", "version"):
                doc = json.loads(SAMPLE.read_bytes())
                image = doc["images"][0]
                if mode == "word":
                    image[1][0] ^= 1
                elif mode == "result":
                    image[2][0][3] ^= 1
                elif mode == "copy":
                    image[2][1] = image[2][0]
                elif mode == "order":
                    doc["images"].reverse()
                elif mode == "missing":
                    del image[2][0]
                elif mode == "extra":
                    doc["extra"] = 1
                elif mode == "bool":
                    doc["seed"] = True
                else:
                    doc["format"] = "unrecognized"
                path.write_text(json.dumps(doc, separators=(",", ":")) + "\n")
                with self.subTest(mode=mode), self.assertRaises(ValueError):
                    corpus.replay(path)
        self.assertEqual(good["functions"] * good["inputs"], 1024)


class ModelTests(unittest.TestCase):
    def setUp(self):
        self.batch = corpus.collect(corpus.Plan(23, 1, 2), hardware=False)
        self.lines = [b"A64CHECK 1\n", b"O 1 1 0 0 0 8388608 8388864 2097152 2097152 1\n",
                      b"O 1 2 1 1 1 8388608 8388864 2097152 2097152 1\n", b"END 1 2 2\n"]

    def test_exact_protocol_and_every_field(self):
        good = b"".join(self.lines)
        self.assertIsNone(models.validate(good, self.batch))
        self.assertTrue(models.request(self.batch).startswith(b"A64CHECK 1\nP 2 4194304 3596551104\n"))
        for i in range(3, 11):
            fields = self.lines[1].split()
            fields[i] = str(int(fields[i]) + 1).encode()
            with self.assertRaisesRegex(ValueError, "mismatch in"):
                models.validate(good.replace(self.lines[1], b" ".join(fields) + b"\n"), self.batch)

    def test_bad_protocol_count_order_and_end(self):
        good = b"".join(self.lines)
        for data in (good[:-1], good + b"\n", good.replace(b"1 2 2", b"2 2 2"),
                     good.replace(self.lines[2], self.lines[1]), good.replace(b"O 1", b"O 2"),
                     good.replace(b"8388608", b"-1"), good.replace(b"A64CHECK", b""),
                     good.replace(self.lines[1], b""), b""):
            with self.assertRaises(ValueError):
                models.validate(data, self.batch)

    def test_model_identity_ignores_adapter_but_report_does_not(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path/"lean-toolchain").write_text("test")
            (path/"A64.lean").write_text("import A64.Exec")
            (path/"test").mkdir()
            before = models.fingerprint(path)
            core = models.fingerprint(path, core_only=True)
            (path/"test/Crosscheck.lean").write_text("-- local adapter")
            self.assertNotEqual(before, models.fingerprint(path))
            self.assertEqual(core, models.fingerprint(path, core_only=True))
            (path/"A64.lean").write_text("import A64.Decode")
            self.assertNotEqual(core, models.fingerprint(path, core_only=True))


class DriverTests(unittest.TestCase):
    def test_ascii_terminal_finishes_the_report(self):
        done = subprocess.run([sys.executable, "-m", "a64check", "replay"],
                              env=dict(os.environ, PYTHONIOENCODING="ascii"),
                              capture_output=True, timeout=30)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("1,024 cases", done.stdout.decode("ascii"))
        self.assertEqual(done.stderr, b"")

    def test_version_and_schedule_are_identifiable_without_a_checkout(self):
        version = subprocess.check_output(
            [sys.executable, "-m", "a64check", "--version"], text=True, timeout=30).strip()
        status, out, err = invoke("replay", "--json")
        self.assertEqual((status, err), (0, ""))
        report = json.loads(out)
        self.assertEqual(version, "a64check " + report["version"])
        self.assertEqual(report["inputs"], 32)
        self.assertEqual(report["cases"], report["inputs"] * report["functions"])

    def test_replay_performs_no_native_execution(self):
        with patch.object(corpus.native, "observe", side_effect=AssertionError):
            status, out, err = invoke("replay", "--json")
        self.assertEqual((status, err), (0, ""))
        self.assertEqual(json.loads(out)["mode"], "replay")
        self.assertEqual(json.loads(out)["models"], [])

    def test_bad_model_cannot_publish_a_recording_or_print_a_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"new.json"
            example = corpus.collect(corpus.Plan(1, 1, 1), hardware=False)
            with patch.object(corpus, "collect", return_value=example):
                status, out, err = invoke("run", "--model", tmp, "--record", path)
            self.assertEqual((status, out), (1, ""))
            self.assertIn("failed", err)
            self.assertFalse(path.exists())

    def test_refuse_clobber_and_invalid_schedule(self):
        status, out, err = invoke("run", "--record", SAMPLE)
        self.assertEqual((status, out), (1, ""))
        self.assertIn("overwrite", err)
        self.assertEqual(invoke("run", "--inputs", 0)[0], 1)
