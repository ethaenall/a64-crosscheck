# SPDX-License-Identifier: Apache-2.0
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import zipfile

import audit_reports as audit


def fixture(offset=0):
    errors = {"browser-doctor": 101, "cargo-run-invalid": 101, "cargo-prove": 1}
    rows = [dict(name=name, expected="error" if name in errors else "success",
                 exit=errors.get(name, 0), ms=900)
            for name in audit.COMMANDS]
    commands = {row["name"]: row for row in rows}
    timings = {}
    for key, start, limit in (("startup", 0, 1000), ("compile", 5000, 60000)):
        samples = [start + n + offset for n in (1, 5, 4, 2, 3)]
        for i, ms in enumerate(samples, 1):
            commands[f"{key}-{i}"]["ms"] = ms
        timings[key] = dict(samples_ms=samples, median_ms=start + 3 + offset, limit_ms=limit)
    return dict(schema=1, version="0.1.0-ci", commit="c" * 40, status="passed", phase="complete",
                python="3.13.0", files_checked=200, developer_tools="clang found by xcrun",
                compiler_sha256="1" * 64, facade_sha256="2" * 64,
                source_sha256="0c846f2cbd060c5c32fd7465a77aca53efcbecd195ad933717ba31e65f946a93",
                archive_sha256="4" * 64, machine=dict(arch="arm64", cpu="Apple M1 (Virtual)", macos="15.2"),
                browser=dict(quarantine="simulated", compiler_and_facade_marked=True, doctor_refused=True),
                commands=rows, timings=timings)


class AuditReports(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.report = Path(root.name) / "mac-report.json"
        self.bundle = Path(root.name) / "artifact.zip"
        self.report.write_text(json.dumps(fixture()), encoding="utf-8")

    def pack(self, payload, name="mac-report.json", extra=False):
        with zipfile.ZipFile(self.bundle, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr(name, payload)
            if extra:
                z.writestr("extra", b"")

    def test_profile(self):
        # Ordered labels from the Foundation #610 five-sample run, LF-separated.
        self.assertEqual(sha256("\n".join(audit.COMMANDS).encode()).hexdigest(),
                         "398152343f559c62b6ece034c0c69e299d771393c71faa1bddfe5f2b660b1707")
        self.assertEqual(audit.audit([self.report]), dict(
            reports=1, commands=72, expected_errors=3, distinct_commits=1,
            median_of_medians_ms=dict(startup=3, compile=5003)))

    def test_zip_and_identity(self):
        self.pack(self.report.read_bytes())
        digest = sha256(self.bundle.read_bytes()).hexdigest()
        pins = dict(commit="c" * 40, archive_sha256="4" * 64, artifact_sha256="sha256:" + digest)
        self.assertEqual(audit.audit([self.bundle], **pins), audit.audit([self.report]))
        for pin in pins:
            with self.subTest(pin=pin), self.assertRaises(audit.InvalidReport):
                audit.audit([self.bundle], **{**pins, pin: "0" * len(pins[pin])})
        with self.assertRaisesRegex(audit.InvalidReport, "duplicate compiler archive"):
            audit.audit([self.report, self.bundle])
        with self.assertRaisesRegex(audit.InvalidReport, "one report"):
            audit.audit([self.report, self.bundle], **pins)

    def test_aggregate_counts_and_compatible_timings_only(self):
        doc = dict(fixture(3), archive_sha256="a" * 64)
        self.pack(json.dumps(doc))
        self.assertEqual(audit.audit([self.report, self.bundle]), dict(
            reports=2, commands=144, expected_errors=6, distinct_commits=1,
            median_of_medians_ms=dict(startup=4.5, compile=5004.5)))
        for changed in (dict(machine=dict(doc["machine"], cpu="Apple M1")),
                        dict(machine=dict(doc["machine"], macos="15.3")),
                        dict(python="3.13.1")):
            self.pack(json.dumps(dict(doc, **changed)))
            self.assertIsNone(audit.audit([self.report, self.bundle])["median_of_medians_ms"])

    def test_incomplete_or_inconsistent_reports(self):
        rows = fixture()["commands"]
        for path, value in (
            (("schema",), True), (("status",), "failed"), (("phase",), "projects"),
            (("files_checked",), 0), (("compiler_sha256",), "x" * 64), (("version",), "0.1.0"),
            (("source_sha256",), "b" * 64), (("python",), "3.11.1"), (("developer_tools",), ""),
            (("machine", "arch"), "x86_64"), (("machine", "macos"), "14.6"),
            (("browser", "doctor_refused"), 1), (("browser", "compiler_and_facade_marked"), False),
            (("commands",), rows[:-1]), (("commands",), rows[::-1]), (("commands", 1), rows[0]),
            (("commands", 0, "exit"), False), (("commands", 0, "ms"), float("inf")),
            (("timings", "startup", "samples_ms"), [3, 2, 4, 5, 1]),
            (("timings", "startup", "samples_ms", 0), True),
            (("timings", "compile", "median_ms"), 5000),
            (("timings", "compile", "limit_ms"), 60001),
            (("timings", "startup", "baseline_ms"), 2),
        ):
            with self.subTest(path=path), self.assertRaises(audit.InvalidReport):
                doc = target = fixture()
                for part in path[:-1]:
                    target = target[part]
                target[path[-1]] = value
                self.report.write_text(json.dumps(doc), encoding="utf-8")
                audit.audit([self.report])
        with self.assertRaisesRegex(audit.InvalidReport, "budget"):
            audit.check(fixture(1000))

    def test_job_and_command_timeouts(self):
        for name, ms in (("startup-warmup", 15001), ("browser-doctor", 45001), ("cargo-build", 120001)):
            doc = fixture()
            next(row for row in doc["commands"] if row["name"] == name)["ms"] = ms
            with self.subTest(name=name), self.assertRaisesRegex(audit.InvalidReport, name):
                audit.check(doc)
        doc = fixture()
        for row in doc["commands"][-15:]:
            row["ms"] = 100000
        with self.assertRaisesRegex(audit.InvalidReport, "job timeout"):
            audit.check(doc)

    def test_expected_errors_must_be_specific(self):
        for name in ("browser-doctor", "cargo-run-invalid", "cargo-prove"):
            for change in (dict(exit=0, expected="success"), dict(exit=2), dict(expected="success")):
                with self.subTest(name=name, change=change), self.assertRaisesRegex(audit.InvalidReport, name):
                    doc = fixture()
                    next(row for row in doc["commands"] if row["name"] == name).update(change)
                    audit.check(doc)

    def test_bad_containers_and_duplicate_fields(self):
        raw = self.report.read_bytes()
        large = raw + b" " * audit.MAX_BYTES
        for data in (large, b"PKbroken", b'{"schema":1,' + raw[1:]):
            self.report.write_bytes(data)
            with self.assertRaises(audit.InvalidReport):
                audit.audit([self.report])
        self.pack(raw)
        # Change just the local filename, leaving the ZIP directory intact.
        self.bundle.write_bytes(self.bundle.read_bytes().replace(b"mac-report.json", b"privatefoo.json", 1))
        with self.assertRaisesRegex(audit.InvalidReport, "^report 1: cannot read a valid Mac report$"):
            audit.audit([self.bundle])
        modified = zipfile.ZipInfo("mac-report.json")
        modified.extra = b"\x01\x00\x00\x00"
        for args in ((raw, modified), (large,), (raw, "../mac-report.json"), (raw, "mac-report.json", True)):
            self.pack(*args)
            with self.assertRaises(audit.InvalidReport):
                audit.audit([self.bundle])

    def test_cli_no_partial_counts_or_input_echo(self):
        doc = fixture()
        doc["commands"][0]["name"] = "private text"
        self.pack(json.dumps(doc))
        result = subprocess.run([sys.executable, "-IB", audit.__file__, self.report, self.bundle],
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertEqual(result.stderr, "report 2: command 1 must be developer-tools\n")
