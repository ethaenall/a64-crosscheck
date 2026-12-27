# SPDX-License-Identifier: Apache-2.0
"""Reject incomplete or inconsistent reports, including ones with a recomputed file digest."""
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import io
import json
import tempfile
import unittest
import matrix


class Reports(unittest.TestCase):
    def setUp(self):
        self.folder = Path(__file__).resolve().parent / "evidence"
        self.report = json.loads((self.folder/"report.json").read_text())
        self.rows = json.loads((self.folder/"differential.json").read_text())

    def reject(self, reason):
        with tempfile.TemporaryDirectory() as root:
            data = json.dumps(self.rows).encode()
            self.report['differential']['results_sha256'] = sha256(data).hexdigest()
            (Path(root)/'differential.json').write_bytes(data)
            (Path(root)/'report.json').write_text(json.dumps(self.report))
            with self.assertRaisesRegex(ValueError, reason):
                matrix.validate(Path(root))

    def test_duplicate_run(self):
        out = io.StringIO()
        with redirect_stdout(out):
            matrix.main([self.folder, self.folder])
        self.assertEqual(out.getvalue().count('| Apple M'), 1)

    def current_envelope(self):
        # Use synthetic metadata only in rejection tests. No new hardware claim.
        name = matrix.manifest.DEFAULT
        spec = matrix.manifest.read(name)
        self.report.update(schema=2, candidate=name, manifest_sha256=matrix.manifest.PINS[name])
        self.report['proof'].update(theorem_audits=list(matrix.gate.check.THEOREMS),
            bitwise={k:dict(sha256=spec[k], words=13, status=status, callee_pc="0x10000c7cc")
                     for k, _, status in matrix.gate.bitops.CASES})

    def test_wrong_entry(self):
        self.current_envelope()
        self.report["proof"]["images"][0]["callee_pc"] = "0x0"
        self.reject("wrong caller")

    def test_wrong_caller_length(self):
        self.current_envelope()
        self.report["proof"]["images"][5]["caller_words"] = 24
        self.reject("wrong caller")

    def test_wrong_platform(self):
        self.current_envelope()
        self.report["platform"] = "10.0"
        self.reject("unknown machine")

    def test_unknown_manifest(self):
        self.current_envelope()
        self.report["manifest_sha256"] = "0" * 64
        self.reject("manifest digest")

    def test_wrong_bitwise_image(self):
        self.current_envelope()
        self.report["proof"]["bitwise"]["and_words"]["sha256"] = "0" * 64
        self.reject("wrong bitwise")

    def test_boolean_status(self):
        self.current_envelope()
        self.report["proof"]["images"][3]["status"] = True
        self.reject("wrong case")

    def test_boolean_count(self):
        self.current_envelope()
        self.report["differential"]["disagreements"] = False
        self.reject("incomplete differential")

    def test_boolean_bitwise_status(self):
        self.current_envelope()
        self.report["proof"]["bitwise"]["and_words"]["status"] = True
        self.reject("wrong bitwise")

    def test_wrong_revision(self):
        self.report["commit"] = 'a' * 40
        self.reject("different candidate")

    def test_proof_only(self):
        self.report['mode'] = 'proof'
        self.reject('combined')

    def test_stale_image(self):
        self.report["proof"]["images"][2]["sha256"] = '0' * 64
        self.reject("wrong executable")

    def test_earlier_images_cannot_stand_in_for_new_compiler(self):
        # Deliberately mix the new compiler identity with old distance images.
        self.current_envelope()
        name = "foundation-ci-d3a2502"
        spec = matrix.manifest.read(name)
        self.report.update(candidate=name, manifest_sha256=matrix.manifest.PINS[name])
        for key in ("commit", "archive_sha256", "compiler_sha256"):
            self.report[key] = spec[key]
        proof = self.report["proof"]
        proof["theorem_sha256"] = spec["theorem_sha256"]
        for case in proof["bitwise"]:
            proof["bitwise"][case]["sha256"] = spec[case]
        self.reject("wrong executable")

    def test_another_binary_with_a_recomputed_digest(self):
        self.current_envelope()
        self.rows[0]["binary_sha256"] = self.rows[1]["binary_sha256"]
        self.reject("unreviewed differential results")

    def test_wrong_program_digest_in_one_mode(self):
        self.current_envelope()
        self.rows[-1]["binary_sha256"] = "1" * 64
        self.reject("unreviewed differential results")

    def test_missing_case(self):
        self.rows.pop(3)
        self.reject("incomplete differential")

    def test_duplicate_case(self):
        self.rows[70] = self.rows[71]
        self.reject("wrong case or result")

    def test_fabricated_expected_result(self):
        self.rows[-1]["status"] = self.rows[-1]["expected_status"] = 0
        self.reject("wrong case or result")

    def test_missing_replay(self):
        self.report["proof"]["fresh_replay"] = False
        self.reject("incomplete proof")

    def test_missing_control(self):
        self.report["differential"]["injected_controls"]["incremental"]["observed"] = 10
        self.reject("missing or changed reduction control")


if __name__ == '__main__':
    unittest.main()
