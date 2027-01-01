# SPDX-License-Identifier: Apache-2.0
"""Compare separate Mac installations without trusting a report's overall verdict."""
import contextlib
from copy import deepcopy
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import verify_preview as preview


class Preview(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.report = self.root / "hosted.json"
        self.kit = self.root / "trusted.tar.gz"
        self.identity = dict(commit="a" * 40, archive_sha256="d" * 64, compiler_sha256="b" * 64,
                             facade_sha256="c" * 64, version="0.1.0-ci", source_sha256="e" * 64,
                             files_checked=1330)
        self.local = dict(self.identity, schema=1, status="passed", phase="complete",
                          machine={"arch": "arm64", "cpu": "Apple M5 Pro", "macos": "27.2"}, commands=[
                              dict(name="build", exit=0, expected="success", ms=300),
                              dict(name="invalid", exit=101, expected="error", ms=50)])
        self.hosted = deepcopy(self.local)
        self.hosted["machine"]["cpu"] = "Apple M1 (Virtual)"
        self.hosted["commands"][0]["ms"] = 500
        self.target = dict(self.identity, status="passed", phase="complete", mismatches=[])
        self.args = [str(self.kit), "--commit", "a" * 40, "--sha256", "d" * 64]
        self.raw = None

    def exercise(self, code, *, compare=True, fail=False, env=None, project=False):
        args = self.args.copy()
        if project:
            args.append("--project-edits")
        if compare:
            self.report.write_text(self.raw if self.raw is not None else json.dumps(self.hosted))
            args += ["--compare-install", str(self.report)]

        def install(opts, root, data):
            self.assertEqual((opts.archive, opts.commit, opts.sha256, opts.samples),
                             (self.kit, "a" * 40, "d" * 64, 5))
            data["phase"] = "browser"
            if fail:
                raise ValueError("private diagnostic")
            data.update(self.local)

        stream = io.StringIO()
        with patch.dict(os.environ, env or {}, clear=True), patch.object(sys, "platform", "darwin"), \
                patch.object(preview.platform, "machine", return_value="arm64"), \
                patch.object(preview, "package_identity", return_value=self.identity) as inspect, \
                patch.object(preview.archive, "verify", side_effect=install) as verify, \
                patch.object(preview.target, "check", return_value=self.target) as target, \
                contextlib.redirect_stdout(stream):
            self.assertEqual(preview.main(args), code)
        self.assertNotIn(str(self.root), stream.getvalue())
        self.assertNotIn("private", stream.getvalue())
        self.inspections = inspect.call_count
        self.installs, self.targets = verify.call_count, target.call_count
        if self.targets:
            target.assert_called_once_with(self.kit, "d" * 64, "a" * 40)
            self.assertFalse(verify.call_args.args[1].exists())
        result = json.loads(stream.getvalue())
        self.assertEqual(result["status"], ["passed", "mismatch", "error"][code])
        return result

    def test_compare_different_hosts_and_timings(self):
        result = self.exercise(0)
        self.assertEqual(result["install"], dict(commands=2, expected_errors=1, matches_reference=True,
                                                 reference_commands=2))
        self.assertEqual(result["machine"], self.local["machine"])
        self.assertEqual(result["reference_sha256"], sha256(self.report.read_bytes()).hexdigest())
        self.assertEqual((self.installs, self.targets), (1, 1))

    def test_unrecognized_local_labels_and_reference_only_fields_stay_private(self):
        self.local["machine"].update(cpu="Apple M5 Pro private", macos="27.2 private", host="private")
        self.hosted["machine"].update(cpu="private", host="private")
        self.assertEqual(self.exercise(0)["machine"], {"arch": "arm64"})

    def test_no_reference_makes_no_comparison_claim(self):
        result = self.exercise(0, compare=False)
        self.assertNotIn("matches_reference", result["install"])
        self.assertNotIn("reference_sha256", result)
        self.assertEqual(self.inspections, 0)
        self.assertEqual((self.installs, self.targets), (1, 1))

    def test_green_install_does_not_hide_linux_target(self):
        self.target.update(status="mismatch", mismatches=["selection/incremental"])
        result = self.exercise(1)
        self.assertTrue(result["install"]["matches_reference"])
        self.assertEqual(result["target"], self.target)

    def test_wrong_command_order_name_count_and_expected_failure_code(self):
        original = self.hosted["commands"]
        for rows, first in [(original[::-1], 1), (original[:1], 2), (original + original, 3),
                            ([dict(original[0], name="private"), original[1]], 1),
                            ([original[0], dict(original[1], exit=1)], 2)]:
            with self.subTest(first=first):
                self.hosted["commands"] = rows
                summary = self.exercise(1)["install"]
                self.assertFalse(summary["matches_reference"])
                self.assertEqual(summary["first_difference"], first)
                self.assertEqual(summary["reference_commands"], len(rows))
                self.assertEqual(summary["difference"], "exit_code" if rows[-1]["exit"] == 1 else "command_list")
                self.assertEqual(self.targets, 1)

    def test_invalid_reference_stops_before_execution(self):
        for changes in [dict(commit="f" * 40), dict(archive_sha256="e" * 64), dict(phase="install"),
                        dict(files_checked=False), dict(source_sha256="bad"), dict(version=""),
                        dict(schema=True), dict(status="failed"), dict(machine={"arch": "x86_64"}),
                        dict(commands=[dict(self.local["commands"][1], exit=256)]),
                        dict(commands=[]), dict(commands=[dict(self.local["commands"][0], exit=False)]),
                        dict(commands=[dict(self.local["commands"][1], expected="success")])]:
            self.hosted = dict(self.local, **changes)
            self.assertEqual(self.exercise(2)["phase"], "reference")
            self.assertEqual((self.installs, self.targets), (0, 0))
        for prefix in ['"status":"failed",', '"ms":Infinity,', '"ms":NaN,']:
            self.raw = '{' + prefix + json.dumps(self.local)[1:]
            self.assertEqual(self.exercise(2)["phase"], "reference")
            self.assertEqual(self.installs, 0)
        self.raw = json.dumps({k: v for k, v in self.local.items() if k != "source_sha256"})
        self.assertEqual(self.exercise(2)["phase"], "reference")
        self.assertEqual(self.installs, 0)

    def test_well_formed_reference_for_wrong_package_stops_before_execution(self):
        for field, value in [("version", "0.2.0"), ("files_checked", 1329),
                             ("compiler_sha256", "0" * 64), ("facade_sha256", "1" * 64),
                             ("source_sha256", "2" * 64)]:
            with self.subTest(field=field), patch.dict(self.hosted, {field: value}):
                self.assertEqual(self.exercise(2)["phase"], "identity")
                self.assertEqual((self.installs, self.targets), (0, 0))

    def test_announced_version_is_independent_of_both_installs(self):
        self.args += ["--expected-version", "0.1.0"]
        for compare in (False, True):
            with self.subTest(compare=compare):
                self.assertEqual(self.exercise(2, compare=compare)["phase"], "identity")
                self.assertEqual((self.installs, self.targets), (0, 0))
        self.args[-1] = "0.1.0-ci"
        self.exercise(0, compare=False)
        self.exercise(0)

    def test_check_identity_across_all_three_reads(self):
        for run in (self.hosted, self.target):
            for field in preview.IDENTITY:
                with self.subTest(field=field), patch.dict(run, {field: "changed"}):
                    self.exercise(2)

    def test_project_edit_mismatch_is_independent_of_install_and_target(self):
        def issue(kit, work, report):
            self.assertTrue(kit.parent.is_dir())
            report.update(step="complete", mismatches=["added/debug"])
        with patch.object(preview.project_edits, "exercise", side_effect=issue) as probe:
            self.exercise(0)
            probe.assert_not_called()
            result = self.exercise(1, project=True)
            self.assertTrue(result["install"]["matches_reference"])
            self.assertEqual(result["target"]["status"], "passed")
            self.assertEqual(result["project"]["mismatches"], ["added/debug"])
            self.hosted["compiler_sha256"] = "0" * 64
            self.assertEqual(self.exercise(2, project=True)["phase"], "identity")
            self.assertEqual(self.installs, 0)
            self.hosted["compiler_sha256"] = self.identity["compiler_sha256"]
            self.local["compiler_sha256"] = "0" * 64
            self.assertEqual(self.exercise(2, project=True)["phase"], "comparison")
            self.assertEqual(self.installs, 1)
            probe.assert_called_once()

    def test_failed_project_keeps_the_install_result(self):
        with patch.object(preview.project_edits, "exercise", side_effect=ValueError("private")):
            result = self.exercise(2, project=True)
        self.assertEqual(result["phase"], "project")
        self.assertTrue(result["install"]["matches_reference"])
        self.assertEqual(self.targets, 0)

    def test_no_execution_with_loader_override(self):
        self.assertEqual(self.exercise(2, env={"DYLD_LIBRARY_PATH": "/tmp"})["phase"], "setup")
        self.assertEqual((self.installs, self.targets), (0, 0))

    def test_install_and_target_errors_remain_separate(self):
        self.assertEqual(self.exercise(2, fail=True)["install_phase"], "browser")
        self.assertEqual(self.targets, 0)
        self.target = dict(status="error", phase="query", reason="RuntimeError")
        result = self.exercise(2)
        self.assertEqual(result["phase"], "target")
        self.assertEqual(result["target"], self.target)
