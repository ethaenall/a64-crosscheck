# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from hashlib import sha256
import math
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import inspect_candidate
import manifest
import performance
import rattle_macos_archive as archive
from verify_candidate import bitops


class Review(unittest.TestCase):
    def test_no_unreviewed_manifest(self):
        with self.assertRaisesRegex(ValueError, "unknown"):
            manifest.read("../tmp")
        with mock.patch.object(Path, "read_bytes", return_value=b"{}"):
            with self.assertRaisesRegex(ValueError, "changed"):
                manifest.read()

    def test_incomplete_manifest_or_wrong_pin(self):
        for key, value in (("libraries", True), ("commit", "HEAD"), ("model", "f" * 63),
                           ("version", "trial"), ("unexpected", 4)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                manifest.parse(json.dumps({**manifest.read(), key: value}))
        data = manifest.read()
        del data["logic_sha256"]
        with self.assertRaises(ValueError):
            manifest.parse(json.dumps(data))

    def test_hosted_summary_matches_the_reviewed_build(self):
        path = Path(__file__).resolve().parents[1] / "results/foundation-ci-e8d88ca.json"
        report = json.loads(path.read_bytes())
        name = report["candidate"]
        self.assertEqual(name, "foundation-ci-e8d88ca")
        spec = manifest.read(name)
        manifest.check_identity(report, spec)
        self.assertEqual(report["manifest_sha256"], manifest.PINS[name])
        self.assertEqual(report["proof"]["theorem_sha256"], spec["theorem_sha256"])

    def test_ci_archive_has_its_own_proof_identity(self):
        original = manifest.read("foundation-f71c807")
        hosted = manifest.read("foundation-ci-e8d88ca")
        # The kernel embeds the compiler build ID. The model and logic
        # match, but the original theorem digest must not be reused.
        self.assertEqual({key for key in original if original[key] != hosted[key]},
                         {"commit", "archive_sha256", "compiler_sha256", "theorem_sha256"})
        for report, spec in ((original, hosted), (hosted, original)):
            with self.assertRaisesRegex(ValueError, "different candidate"):
                manifest.check_identity(report, spec)

    def test_mac_branch_report_uses_its_own_images(self):
        path = Path(__file__).resolve().parents[1] / "results/foundation-ci-d3a2502.json"
        result = json.loads(path.read_bytes())
        name = "foundation-ci-d3a2502"
        spec = manifest.read(name)
        self.assertEqual(result["candidate"], name)
        self.assertEqual(result["manifest_sha256"], manifest.PINS[name])
        manifest.check_identity(result, spec)
        self.assertEqual(result["proof"]["theorem_sha256"], spec["theorem_sha256"])
        self.assertEqual({i["name"]: i["sha256"] for i in result["proof"]["images"]},
                         spec["distance_images"])

    def test_same_proof_with_new_distance_images(self):
        old = manifest.distance_source(manifest.read("foundation-ci-e8d88ca"))
        self.assertEqual(old, manifest.distance_source(manifest.read()))
        new = manifest.distance_source(manifest.read("foundation-ci-d3a2502"))
        # Digest of observations regenerated from the signed binaries.
        self.assertEqual(sha256(new.encode()).hexdigest(),
                         "f9dd80b7d51e83597e210ed36de6091522d355b268a8787f088dabb34a689dc0")
        changes = [(a, b) for a, b in zip(old.splitlines(), new.splitlines(), strict=True) if a != b]
        self.assertEqual(len(changes), 9)
        for before, after in changes:
            self.assertIn(" Mach-O SHA-256 ", before)
            self.assertEqual(before[:-64], after[:-64])

    def test_distance_pin_names_and_values_are_exact(self):
        spec = manifest.read("foundation-ci-d3a2502")
        good = spec["distance_images"]
        missing = {k: v for k, v in good.items() if k != "base"}
        for pins in (None, [], missing, dict(good, extra=good["base"]),
                     dict(missing, unknown=good["base"]), dict(good, base=False),
                     dict(good, base="f" * 63), dict(good, base="f" * 64 + "\n")):
            with self.subTest(pins=pins), self.assertRaisesRegex(ValueError, "distance image pins"):
                manifest.parse(json.dumps(dict(spec, distance_images=pins)))

    def test_untrusted_inspection(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.tar.gz"
            bad.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                inspect_candidate.inspect(bad, "0" * 64, "f" * 40, manifest.DEFAULT)
            self.assertEqual([bad], list(Path(tmp).iterdir()))

    def test_changed_bitwise_image_never_runs(self):
        with mock.patch.object(bitops.subprocess, "run") as run, \
                mock.patch.object(bitops, "digest", return_value="0" * 64):
            with self.assertRaisesRegex(ValueError, "changed bitwise"):
                bitops.verify(Path("rattle"), Path("work"), manifest.read())
            self.assertEqual(run.call_count, 2)
            self.assertEqual([x.args[0][1] for x in run.call_args_list], ["mir", "arm64-link"])


class Trend(unittest.TestCase):
    @staticmethod
    def commands(report):
        rows = []
        for name in ("startup", "compile"):
            rows.append(dict(name=name + "-warmup", ms=9000, expected="success", exit=0))
            for i, ms in enumerate(report["timings"][name]["samples_ms"], 1):
                rows.append(dict(name=f"{name}-{i}", ms=ms, expected="success", exit=0))
                if name == "compile":
                    rows.append(dict(name=f"compile-{i}-run", ms=20, expected="success", exit=0))
        return rows

    def setUp(self):
        self.first = dict(schema=1, phase="complete", status="passed", commit="a" * 40, version="0.1.0-ci",
                          machine=dict(cpu="Apple M5 Pro", arch="arm64", macos="27.2"),
                          compiler_sha256="a" * 64, source_sha256="b" * 64, archive_sha256="c" * 64,
                          timings={"startup": dict(samples_ms=[9, 10, 350], median_ms=10),
                                   "compile": dict(samples_ms=[995, 1000, 1002], median_ms=1000)})
        self.first["commands"] = self.commands(self.first)
        self.second = deepcopy(self.first)
        self.second.update(commit="b" * 40, archive_sha256="d" * 64, version="0.2.0-ci")

    def compare(self):
        with tempfile.TemporaryDirectory() as t:
            paths = []
            for i, report in enumerate((self.first, self.second)):
                p = Path(t) / str(i)
                p.write_text(json.dumps(report))
                paths.append(p)
            return performance.summarize(paths)

    def test_allow_noise_and_reject_slowdown(self):
        self.second["timings"]["startup"] = dict(samples_ms=[12, 30, 80], median_ms=30)
        self.second["commands"] = self.commands(self.second)
        self.assertFalse(self.compare()["regression"])
        self.second["timings"]["compile"] = dict(samples_ms=[1000, 1501, 1600], median_ms=1501)
        self.second["commands"] = self.commands(self.second)
        self.assertTrue(self.compare()["runs"][1]["compile"]["regression"])

    def test_extra_machine_fields_stay_out_of_the_trend(self):
        expected = dict(self.first["machine"])
        for report in (self.first, self.second):
            report["machine"]["hostname"] = "private-host"
        result = self.compare()
        self.assertEqual(result["machine"], expected)
        self.assertNotIn("private-host", json.dumps(result))

    def test_incompatible_machine(self):
        self.second["machine"]["cpu"] = "Apple M2"
        with self.assertRaisesRegex(ValueError, "must match"):
            self.compare()

    def test_changed_example(self):
        self.second["source_sha256"] = "9" * 64
        with self.assertRaisesRegex(ValueError, "must match"):
            self.compare()

    def test_duplicate(self):
        self.second = self.first
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.compare()

    def test_duplicate_different_format(self):
        self.second = dict(reversed(list(self.first.items())))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.compare()

    def test_invalid_identity(self):
        for k, v in (("schema", True), ("version", None), ("version", "x")):
            self.second = dict(self.first, **{k: v})
            with self.assertRaisesRegex(ValueError, "complete Apple"):
                self.compare()

    def test_false_median(self):
        self.second["timings"]["compile"]["median_ms"] = 1
        with self.assertRaisesRegex(ValueError, "incorrect median"):
            self.compare()

    def test_bad_samples(self):
        for bad in (False, 0, -1, None, float("inf"), float("nan")):
            self.second["timings"]["startup"]["samples_ms"][0] = bad
            with self.assertRaisesRegex(ValueError, "invalid samples"):
                archive.check_timings(self.second)
            message = "invalid JSON number" if isinstance(bad, float) and not math.isfinite(bad) else "invalid samples"
            with self.assertRaisesRegex(ValueError, message):
                self.compare()

    def test_reject_stale_summary_in_trend_and_baseline(self):
        for command in self.first["commands"]:
            if command["name"] in ("compile-1", "compile-2", "compile-3"):
                command["ms"] *= 3
        with self.assertRaisesRegex(ValueError, "commands"):
            self.compare()
        with self.assertRaisesRegex(ValueError, "commands"):
            archive.compare(self.second, self.first)

    def test_command_order_and_outcome_matter(self):
        rows = self.first["commands"]
        for changed in (None, [], rows[1:], rows[:2] + rows[3:], rows + [rows[2]],
                        [rows[0], rows[2], rows[1], *rows[3:]],
                        [rows[4], *rows[:4], *rows[5:]]):
            with self.subTest(rows=changed), self.assertRaisesRegex(ValueError, "commands"):
                self.second["commands"] = changed
                self.compare()
        for change in (dict(exit=1), dict(exit=False), dict(expected="error"), dict(ms=True),
                       dict(ms=0), dict(ms=float("nan")), dict(name="startup-01")):
            with self.subTest(change=change):
                self.second["commands"] = [rows[0], dict(rows[1], **change), *rows[2:]]
                with self.assertRaisesRegex(ValueError, "commands"):
                    archive.check_timings(self.second)
                message = "invalid JSON number" if not math.isfinite(change.get("ms", 0)) else "commands"
                with self.assertRaisesRegex(ValueError, message):
                    self.compare()

    def test_warmup_and_unrelated_commands_are_not_samples(self):
        self.second["commands"][0]["ms"] = 1
        self.second["commands"].append(dict(name="cargo-run-invalid", ms=3, expected="error", exit=1))
        self.assertFalse(self.compare()["regression"])
        archive.compare(self.second, self.first)
        self.assertEqual(self.second["timings"]["compile"]["baseline_ms"], 1000)

    def test_helper_records_must_be_valid_even_when_untimed(self):
        rows = self.first["commands"]
        for change in (dict(ms=float("nan")), dict(ms=float("inf")), dict(ms=True),
                       dict(ms=-3), dict(exit=3), dict(exit=False),
                       dict(expected="error"), dict(expected="error", exit=-9)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.second["commands"] = deepcopy(rows)
                helper = next(c for c in self.second["commands"] if c["name"] == "compile-1-run")
                helper.update(change)
                self.compare()

    def test_malformed_helper_does_not_echo_private_fields(self):
        helper = next(c for c in self.second["commands"] if c["name"] == "compile-1-run")
        helper.update(name="/private/example", exit=3)
        with self.assertRaisesRegex(ValueError, "commands") as caught:
            self.compare()
        self.assertNotIn(helper["name"], str(caught.exception))

    def test_reader_rejects_non_json_numbers(self):
        for value in ("NaN", "Infinity", "-Infinity"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                archive.parse_report('{"ms": ' + value + '}')

    def test_reject_duplicate_json_fields(self):
        text = json.dumps(self.second).replace('"ms": 9,', '"ms": 90, "ms": 9,', 1)
        self.assertNotEqual(text, json.dumps(self.second))
        with tempfile.TemporaryDirectory() as t:
            first, second = Path(t) / "first", Path(t) / "second"
            first.write_text(json.dumps(self.first))
            second.write_text(text)
            with self.assertRaisesRegex(ValueError, "duplicate"):
                performance.summarize([first, second])

    def test_archive_rejects_bad_baseline(self):
        for change in (dict(phase="example"), dict(status="failed"), dict(schema=True),
                       dict(machine=dict(self.first["machine"], cpu="Apple M2"))):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "baseline"):
                archive.compare(self.second, dict(self.first, **change))
        self.first["timings"]["compile"]["median_ms"] *= 2
        with self.assertRaisesRegex(ValueError, "incorrect median"):
            archive.compare(self.second, self.first)

    def test_sample_counts_must_match_within_each_report(self):
        self.second["timings"]["startup"] = dict(samples_ms=[4, 5, 6, 7, 8], median_ms=6)
        self.second["commands"] = self.commands(self.second)
        with self.assertRaisesRegex(ValueError, "sample counts"):
            self.compare()
        self.second["timings"]["compile"] = dict(samples_ms=[5, 6, 7, 8, 9], median_ms=7)
        self.second["commands"] = self.commands(self.second)
        self.assertFalse(self.compare()["regression"])
