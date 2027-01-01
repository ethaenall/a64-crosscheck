# SPDX-License-Identifier: Apache-2.0
"""Fail closed when a control breaks the build or fails at the wrong step."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

from controls import call_controls


class CallControls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.project = Path(temp.name)
        self.source = self.project / "A64/Exec.lean"
        self.source.parent.mkdir()
        self.original = "  | .bl imm => writeReg { s with pc := branchTarget s.pc imm } 30 (s.pc + 4)\n"
        self.source.write_text(self.original)
        proof = self.project / "test/Mixed/Call.lean"
        proof.parent.mkdir(parents=True)
        proof.write_text("theorem bl16_step ...\n  rfl\ntheorem bl16_preserves ...\n")

    def test_unrelated_or_missing_rejections_do_not_count(self):
        error = "test/Mixed/Call.lean:2:2: error: Tactic `rfl` failed"
        for status, log in ((0, ""), (1, "build failed"), (2, error), (1, error * 2),
                            (1, error.replace(":2:2:", ":1:2:")),
                            (1, error.replace("rfl", "simp"))):
            bad = subprocess.CompletedProcess([], status, log)
            with self.subTest(status=status, log=log), patch("controls.subprocess.run", return_value=bad):
                with self.assertRaisesRegex(RuntimeError, "wrong or missing rejection"):
                    call_controls(self.project, Mock())
                self.assertEqual(self.source.read_text(), self.original)

    def test_failed_model_build_restores_source_without_running_faulty_proof(self):
        build = Mock(side_effect=[None, RuntimeError("broken A64"), None])
        with patch("controls.subprocess.run") as lean, self.assertRaisesRegex(RuntimeError, "broken A64"):
            call_controls(self.project, build)
        lean.assert_not_called()
        self.assertEqual(self.source.read_text(), self.original)
        self.assertEqual(build.call_count, 3)
