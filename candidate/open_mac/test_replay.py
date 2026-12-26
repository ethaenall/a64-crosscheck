# SPDX-License-Identifier: Apache-2.0
"""Public replay must use exactly the reviewed words or refuse execution."""
from pathlib import Path
import unittest
from unittest.mock import patch

from hardware.native import _REVIEWED
import replay


class RecordedBodyTests(unittest.TestCase):
    def test_record_matches_the_hardware_allowlist(self):
        source = replay.b.reviewed_source()
        self.assertEqual(replay.distance_words(source), list(_REVIEWED))

    def test_missing_extra_or_malformed_body(self):
        source = replay.b.reviewed_source()
        for invalid in ("", source + source, source.replace("0x17fffebd", "0x17fffeb"),
                        source.replace("0x17fffebd,", "")):
            with self.subTest(length=len(invalid)), self.assertRaises(ValueError):
                replay.distance_words(invalid)

    def test_changed_instruction_refused_before_assembly(self):
        source = replay.b.reviewed_source().replace("0x17fffebd", "0x17fffebc")
        with patch("subprocess.run") as build, self.assertRaisesRegex(ValueError, "unreviewed"):
            replay.check.exercise(Path("absent"), replay.distance_words(source))
        build.assert_not_called()

    def test_unknown_model_is_rejected_before_replay(self):
        with patch.object(replay.sys, "argv", ["replay.py", "model"]), \
                patch.dict(replay.check.MODELS, current="0" * 64), \
                patch.object(replay.check, "prove") as prove, \
                self.assertRaisesRegex(ValueError, "unexpected model"):
            replay.main()
        prove.assert_not_called()
