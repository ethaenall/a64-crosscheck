# SPDX-License-Identifier: Apache-2.0
"""Portable checks on the inputs to the Lean replay."""

import sys
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify


class ProofInputs(unittest.TestCase):
    def test_axioms_for_every_public_theorem(self):
        lines = [f"'Indirect.{n}' depends on axioms: [propext, Quot.sound]"
                 for n in verify.THEOREMS]
        self.assertEqual(verify.audit("\n".join(lines)), ["Quot.sound", "propext"])
        for broken in (lines[1:], lines + [lines[0]], lines[:-1]):
            with self.assertRaisesRegex(ValueError, "one axiom report"):
                verify.audit("\n".join(broken))
        for unexpected in ("sorryAx", "Lean.ofReduceBool", "propext, other"):
            with self.assertRaisesRegex(ValueError, "unexpected axioms"):
                verify.audit("\n".join(lines).replace("propext", unexpected, 1))

    def test_only_complete_word_images(self):
        words = verify.probe.expected_words("blr30")
        self.assertIn("0xd63f03c0", verify.bridge("blr30", words))
        wrong_type_or_range = [(n,) + words[1:] for n in (-1, True, 2**32, "0")]
        for bad in [words[:-1], words + (1,), *wrong_type_or_range]:
            with self.assertRaisesRegex(ValueError, "nine unsigned"):
                verify.bridge("blr30", bad)
        with self.assertRaises(ValueError):
            verify.bridge("other", words)

    def test_unreviewed_sources_never_reach_lake(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model = root / "arm64-model"
            (model / "A64").mkdir(parents=True)
            for module in verify.SOURCES:
                (model / (module + ".lean")).write_bytes(b"-- wrong revision\n")
            (model / "lakefile.lean").write_text("untrusted build file")
            with patch.object(sys, "argv", ["verify.py", tmp, "--native", "1"]), \
                 patch.object(verify, "lake") as build, patch.object(verify.probe, "run") as run:
                with self.assertRaisesRegex(ValueError, "unexpected Foundation"):
                    verify.main()
                build.assert_not_called()
                run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
