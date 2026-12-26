# SPDX-License-Identifier: Apache-2.0
"""Check wrong-host and stale-edit failure paths without requiring a Mac."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import run_open as runner


class TargetTests(unittest.TestCase):
    def run_probe(self, codes=(71, 73, 71), extra=""):
        rows = [(value, "a" * 64) for value in codes]
        with tempfile.TemporaryDirectory() as temp, \
                patch.object(runner.differential, "session", return_value=rows) as compile_cases, \
                patch.object(runner.subprocess, "run") as query:
            query.return_value.stdout = ('target_arch="aarch64"\ntarget_family="unix"\ntarget_os="macos"\n'
                                         'target_vendor="apple"\nunix\n' + extra)
            result = runner.target_check(Path("kit"), Path(temp))
            self.assertEqual([call.args[3] for call in compile_cases.call_args_list],
                             ["baseline", "optimized", "incremental"])
            self.assertTrue(all(call.kwargs["rust_dialect"] for call in compile_cases.call_args_list))
            return result

    def test_edits_affect_only_the_apple_branch(self):
        first = runner.TargetCase(0, 71).source()
        second = runner.TargetCase(1, 73).source()
        self.assertEqual(first.replace("{ 71 }", "{ 73 }"), second)
        self.assertIn("{ 19 }", second)
        self.assertIn("{ 31 }", second)
        rows = self.run_probe()["modes"]["incremental"]
        self.assertEqual([r["observed"] for r in rows], [71, 73, 71])

    def test_wrong_os(self):
        with self.assertRaisesRegex(ValueError, "expected 71, got 19"):
            self.run_probe((19, 19, 19))

    def test_stale_edit(self):
        with self.assertRaisesRegex(ValueError, "expected 73, got 71"):
            self.run_probe((71, 71, 71))

    def test_missing_result(self):
        with self.assertRaises(ValueError):
            self.run_probe((71, 73))

    def test_conflicting_settings(self):
        with self.assertRaisesRegex(ValueError, "wrong Mac target"):
            self.run_probe(extra='target_os="linux"\n')

    def test_reject_conflicting_or_duplicate_family_flags(self):
        for flag in ("windows", "unix"):
            with self.subTest(flag=flag), self.assertRaisesRegex(ValueError, "wrong Mac target"):
                self.run_probe(extra=flag + "\n")
