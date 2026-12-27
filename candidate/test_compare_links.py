# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import compare_links as links


class CompareLinks(unittest.TestCase):
    def setUp(self):
        self.record = json.loads((Path(__file__).resolve().parents[1] /
                                  "results/foundation-linked-images.json").read_bytes())
        self.images = {key: (row["before"], 0x10000C000, b"same")
                       for key, row in self.record["files"].items()}

    def test_record_uses_each_candidates_pinned_binaries(self):
        self.assertEqual(self.record["before"], "foundation-ci-e8d88ca")
        self.assertEqual(self.record["after"], "foundation-ci-d3a2502")
        for row in self.record["files"].values():
            self.assertEqual((row["address"], row["bytes"]), ("0x10000c000", 16384))
            self.assertRegex(row["shared_text_sha256"], r"^[a-f0-9]{64}$")
            self.assertNotEqual(row["before"], row["after"])
        for side in ("before", "after"):
            spec = links.manifest.read(self.record[side])
            stamps = {case: digest for case, _, _, digest in links.fixtures(spec)}
            self.assertEqual(stamps, {name: row[side] for name, row in self.record["files"].items()})
            self.assertEqual(len(stamps), 11)

    def test_same_text_with_a_different_container(self):
        other = dict(self.images, base=("f" * 64, 0x10000C000, b"same"))
        pair = links.compare(self.images, other)["base"]
        self.assertNotEqual(pair["before"], pair["after"])
        self.assertEqual(pair["bytes"], 4)

    def test_wrong_address_bytes_or_membership(self):
        stamp, address, text = self.images["base"]
        for row in [(stamp, address + 4, text), (stamp, address, b"else")]:
            with self.assertRaisesRegex(ValueError, "changed instruction section"):
                links.compare(self.images, dict(self.images, base=row))
        with self.assertRaisesRegex(ValueError, "incomplete image set"):
            links.compare(self.images, {})

    def test_unreviewed_link_rejected_before_text_comparison(self):
        with tempfile.TemporaryDirectory() as temp:
            def emit(argv, **kwargs):
                Path(argv[argv.index("--output") + 1]).write_bytes(b"changed image")

            with mock.patch.object(links.subprocess, "run", side_effect=emit), \
                    mock.patch.object(links.b, "text_segment") as inspect:
                with self.assertRaisesRegex(ValueError, "unreviewed image"):
                    links.link("compiler", Path(temp) / "base", "test", "fn main() {}", "0" * 64)
                inspect.assert_not_called()


if __name__ == "__main__":
    unittest.main()
