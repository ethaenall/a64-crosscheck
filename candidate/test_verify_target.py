# SPDX-License-Identifier: Apache-2.0
"""Faults that must be visible even when a compiler emits a valid Mach-O."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import verify_target as target


def completed(stdout="", stderr="", code=0):
    return subprocess.CompletedProcess([], code, stdout, stderr)


class Target(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.kit = self.root / "kit"
        self.wanted = (target.FIXTURES / "platform.stdout").read_bytes()
        self.cfg = "\n".join(target.CFG) + "\n"

    def observe(self, *, query=None, stdout=None, stderr=b"", change=None):
        def session(kit, root, env, mode, edits, *, rust_dialect):
            name = "selection" if rust_dialect else "modules"
            rows = [(case.mac, "0" * 64) for case in edits]
            if change:
                change(name, mode, rows)
            return rows

        platform = completed(self.wanted if stdout is None else stdout, stderr)
        report = {}
        with patch.object(target.archive, "invoke", return_value=query or completed(self.cfg)), \
                patch.object(target.differential, "session", side_effect=session), \
                patch.object(target.cases, "native"), patch.object(target.archive, "runner"), \
                patch.object(subprocess, "run", return_value=platform) as execute:
            target.observe(self.kit, self.root, {}, report)
            execute.assert_called_once_with([self.root / "platform"], cwd=self.root, env={},
                                            stdin=subprocess.DEVNULL, check=True,
                                            capture_output=True, timeout=10)
        return report

    def test_known_target_and_unrelated_features(self):
        good = self.observe(query=completed(self.cfg + 'target_feature="neon"\n'))
        self.assertEqual((good["status"], good["mismatches"]), ("passed", []))
        for family, values in [("selection", [71, 71, 73, 73, 71]), ("modules", [53, 55, 55, 53])]:
            self.assertEqual(set(good[family]), {"baseline", "optimized", "incremental"})
            for runs in good[family].values():
                self.assertEqual([r["exit"] for r in runs], values)

    def test_query_accepts_neither_missing_nor_conflicting_settings(self):
        for query in [completed(self.cfg, code=1), completed(""), completed(self.cfg + "windows\n"),
                      completed(self.cfg + "unix\n"), completed(self.cfg + 'target_arch="x86_64"\n'),
                      completed(self.cfg.replace('target_os="macos"', 'target_os="linux"'))]:
            with self.subTest(query=query):
                self.assertEqual(self.observe(query=query)["mismatches"], ["query"])

    def test_each_wrong_binary_is_detected_even_with_correct_query(self):
        for name, count in [("selection", 5), ("modules", 4)]:
            for mode in ("baseline", "optimized", "incremental"):
                for row in range(count):
                    def fail(family, build, rows):
                        if (family, build) == (name, mode):
                            rows[row] = (19, rows[row][1])

                    with self.subTest(name=name, mode=mode, row=row):
                        report = self.observe(change=fail)
                        self.assertEqual(report["status"], "mismatch")
                        self.assertEqual(report["mismatches"], [f"{name}/{mode}"])

    def test_missing_and_extra_results_are_errors(self):
        for change in (lambda n, m, rows: rows.pop(), lambda n, m, rows: rows.append(rows[-1])):
            with self.assertRaises(ValueError):
                self.observe(change=change)

    def test_compiler_cannot_report_a_correct_target_with_linux_library_values(self):
        for old, new, field in [("macos", "linux", "arch_os_family"), (".dylib", ".so", "dynamic_library"),
                                ("exe=[][]", "exe=[.exe][exe]", "executable"), ("63", "36", "long_filename")]:
            with self.subTest(old=old):
                self.assertIn(old.encode(), self.wanted)
                report = self.observe(stdout=self.wanted.replace(old.encode(), new.encode()))
                self.assertEqual(report["mismatches"], ["platform"])
                self.assertEqual(report["platform"]["differences"], [field])
        for output, error in [(self.wanted + b"private", b""), (b"", b""), (self.wanted, b"private")]:
            report = self.observe(stdout=output, stderr=error)
            self.assertEqual(report["mismatches"], ["platform"])
            self.assertNotIn("private", json.dumps(report))

    def test_platform_digest_and_verdict_use_exact_bytes(self):
        for newline in (b"\r", b"\r\n"):
            wire = self.wanted.replace(b"\n", newline)
            with self.subTest(newline=newline):
                report = self.observe(stdout=wire)
                self.assertEqual(report["mismatches"], ["platform"])
                self.assertEqual(report["platform"]["stdout_sha256"], target.sha256(wire).hexdigest())

    def test_sibling_edits_do_not_touch_the_root_or_other_files(self):
        source = self.root / "input.rt"
        for index, case in enumerate(target.MODULES):
            # Pin timestamps to a sentinel. A same-byte rewrite should fail too.
            for path in self.root.iterdir():
                os.utime(path, (1, 1))
            target.differential._write_case(source, case, False)
            changed = {p.name for p in self.root.iterdir() if p.stat().st_mtime > 1}
            self.assertEqual(changed, [
                {"input.rt", "pick.rt", "pick.arm64-macos.rt", "pick.aarch64-linux.rt"},
                {"pick.arm64-macos.rt"}, {"pick.rt"}, {"pick.arm64-macos.rt"}][index])
            self.assertIn("{ %d }" % [53, 55, 55, 53][index], (self.root / "pick.arm64-macos.rt").read_text())
            self.assertIn("{ %d }" % [17, 17, 29, 29][index], (self.root / "pick.rt").read_text())

    def test_bad_digest_never_launches_the_compiler(self):
        archive = self.root / "input"
        archive.write_bytes(b"anything")
        with patch.object(sys, "platform", "darwin"), patch.object(target.platform, "machine", return_value="arm64"), \
                patch.dict(target.os.environ, {}, clear=True), patch.object(target, "observe") as observe:
            bad = target.check(archive, "0" * 64, "a" * 40)
            self.assertEqual((bad["status"], bad["phase"]), ("error", "archive"))
            observe.assert_not_called()

    def test_sibling_library_required_before_executing_the_compiler(self):
        for path in ["", "/usr/local/lib/libantt_facade.dylib", "@loader_path/libantt_facade.dylib"]:
            def run(name, argv):
                return completed("\t" + path + " (compatibility version 1.0.0)" if name == "linkage" else "arm64")

            with self.subTest(path=path), patch.object(sys, "platform", "darwin"), \
                    patch.object(target.platform, "machine", return_value="arm64"), \
                    patch.dict(os.environ, {}, clear=True), patch.object(target.archive, "unpack", return_value=self.kit), \
                    patch.object(target.archive, "inspect_package", return_value={}), \
                    patch.object(target.archive, "runner", return_value=run), \
                    patch.object(target.cases, "native"), patch.object(target, "observe") as observe:
                report = target.check(self.root / "archive", "a" * 64, "b" * 40)
                if path.startswith("@loader_path/"):
                    observe.assert_called_once()
                else:
                    observe.assert_not_called()
                    self.assertEqual((report["status"], report["phase"]), ("error", "binaries"))

    def test_optional_recovery_can_fail_an_otherwise_passing_archive(self):
        def launcher(name, argv):
            return completed("\t@loader_path/libantt_facade.dylib (" if name == "linkage" else "arm64")

        def passed(kit, root, env, report):
            report.update(phase="complete", status="passed", mismatches=[])

        rows = {mode: [dict(step=s[0], matches=True) for s in target.sibling_recovery.STEPS]
                for mode in ("baseline", "incremental")}
        args = ["verify_target.py", "test.tgz", "--sha256", "0" * 64, "--commit", "a" * 40]

        def run(code):
            output = io.StringIO()
            with patch.object(sys, "argv", args), contextlib.redirect_stdout(output):
                self.assertEqual(target.main(), code)
            return json.loads(output.getvalue())

        with patch.object(sys, "platform", "darwin"), patch.object(target.platform, "machine", return_value="arm64"), \
                patch.dict(os.environ, {}, clear=True), patch.object(target.archive, "unpack", return_value=self.kit), \
                patch.object(target.archive, "inspect_package", return_value={}), \
                patch.object(target.archive, "runner", return_value=launcher), patch.object(target.cases, "native"), \
                patch.object(target, "observe", passed), patch.object(target.sibling_recovery, "run", return_value=rows) as probe:
            self.assertNotIn("sibling_recovery", run(0))
            probe.assert_not_called()
            args.append("--sibling-recovery")
            self.assertEqual(run(0)["status"], "passed")
            rows["incremental"][1]["matches"] = False
            self.assertEqual(run(1)["mismatches"], ["sibling_recovery/incremental"])
            rows["incremental"].pop()
            self.assertEqual(run(2)["phase"], "sibling_recovery")
            rows.pop("incremental")
            self.assertEqual(run(2)["status"], "error")

    def test_cli_separates_mismatch_from_bad_input(self):
        args = ["verify_target.py", "demo.tgz", "--commit", "a" * 40, "--sha256", "0" * 64]
        for status, code in [("passed", 0), ("mismatch", 1), ("error", 2)]:
            stream = io.StringIO()
            with patch.object(sys, "argv", args), patch.object(target, "check", return_value={"status": status}), \
                    contextlib.redirect_stdout(stream):
                self.assertEqual(target.main(), code)
                self.assertEqual(json.loads(stream.getvalue())["status"], status)
