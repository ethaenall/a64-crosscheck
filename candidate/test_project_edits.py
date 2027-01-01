# SPDX-License-Identifier: Apache-2.0
"""Check the verifier against a driver that follows the files visible to it."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import project_edits as edits


class ProjectEdits(unittest.TestCase):
    def exercise(self, fault=None):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        work = Path(temp.name) / "project"
        project = work / "sample"
        src = project / "src"
        snapshots = []
        calls = []

        def new(label, argv):
            self.assertEqual(argv[-3:], ["new", "--no-agents", "sample"])
            src.mkdir(parents=True)

        def invoke(args, cwd, env, timeout, interact):
            self.assertEqual(cwd, project)
            self.assertEqual((src / "main.rt").read_bytes(), edits.MAIN)
            mac = src / "pick.arm64-macos.rt"
            generic = src / "pick.rt"
            active = mac if mac.is_file() else generic
            deny = "--warnings" in args
            if fault == "wrong-lint" and deny:
                active = generic
            body = active.read_text()
            calls.append(args[3])
            if "true" in body:
                err = ("error: expected `u32`, found `bool`\n --> src/" + active.name +
                       ":1:25\nerror: could not compile `sample`\n")
                return subprocess.CompletedProcess([], 101, "17\n" if fault == "stale-run" else "", err)
            if deny and "let " in body:
                var = re.search(r"let (\w+)", body)[1]
                err = (f"warning: unused variable: `{var}` [unused_variables]\n --> src/{active.name}:1:29\n"
                       "error: there is a warning, and `--warnings deny` makes a warning an error\n")
                return subprocess.CompletedProcess([], 101, "", err)
            if args[3] == "check":
                return subprocess.CompletedProcess([], 0, "", "")
            mode = "release" if "--release" in args else "debug"
            image = project / "target" / mode / "sample"
            image.parent.mkdir(exist_ok=True, parents=True)
            value = re.search(r"(\d+) }", body)[1] + "\n"
            if mac.exists():
                snapshots.append((mode, body, mac.stat().st_mtime_ns))
            if not image.exists() or image.read_text() != value or fault == "rebuild":
                part = image.with_suffix(".part")
                part.write_text("17\n" if fault == "stale-file" else value)
                part.replace(image)
            return subprocess.CompletedProcess([], 0, value, "")

        def launch(argv, **kwargs):
            data = argv[0].read_bytes()
            if fault == "crlf":
                data = data.replace(b"\n", b"\r\n")
            return subprocess.CompletedProcess([], 0, data, b"private" if fault == "stderr" else b"")

        report = {}
        with patch.object(edits.archive, "runner", return_value=new), \
                patch.object(edits.archive, "invoke", side_effect=invoke), \
                patch.object(edits.cases, "native"), patch.object(subprocess, "run", side_effect=launch):
            edits.exercise(work / "kit", work, report)
        self.assertNotIn("private", json.dumps(report))
        self.assertNotIn(str(work), json.dumps(report))
        self.assertEqual(report["step"], "complete")
        self.assertEqual(len(calls), 21)
        return report, snapshots

    def test_mac_twin_appears_changes_and_disappears(self):
        report, snapshots = self.exercise()
        self.assertEqual(report["mismatches"], [])
        for mode in ("debug", "release"):
            before, cached, edited = [s for s in snapshots if s[0] == mode][:3]
            self.assertEqual(before, cached)
            self.assertEqual(before[2], edited[2])
            self.assertEqual(before[1].replace("53", "55"), edited[1])
        self.assertEqual([c["printed"] for c in report["cases"] if c["case"].endswith("/debug")],
                         ["17", "53", "53", "55", "empty", "55", "17"])

    def test_rebuilds_stale_files_stale_runs_and_wrong_lints(self):
        for fault, case in [("rebuild", "unchanged/debug"), ("stale-file", "added/release"),
                            ("stale-run", "bad-mac/debug"), ("wrong-lint", "repeat-warning/deny"),
                            ("crlf", "fallback/debug"), ("stderr", "fallback/release")]:
            with self.subTest(fault=fault):
                self.assertIn(case, self.exercise(fault)[0]["mismatches"])

    def test_diagnostic_must_identify_the_right_error_and_location(self):
        correct = "error: expected `u32`, found `bool`\n --> src/pick.arm64-macos.rt:1:25\n"
        note = "error: could not compile `sample`"
        for wrong in (correct.replace("25", "24") + note, correct + note + "\n" + note,
                      correct + "extra", "note: `rattle lint` could not run"):
            self.assertEqual(edits.diagnosis(wrong), "other")
