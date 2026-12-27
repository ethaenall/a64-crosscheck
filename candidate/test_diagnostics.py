# SPDX-License-Identifier: Apache-2.0
"""The two bad incremental edits share a single diagnostic stream."""
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

import rattle_macos_cases as cases


TYPE = "error: expected `u32`, found `bool`\n --> incremental.rt:1:26\n"
SYNTAX = "error: expected an expression\n --> incremental.rt:1:21\n"


class Diagnostics(unittest.TestCase):
    def test_rejects_incorrect_edits_before_running_any_output(self):
        # These all contain both expected messages and the two location suffixes.
        bad = {
            "reordered": SYNTAX + TYPE,
            "duplicate": TYPE + TYPE + SYNTAX,
            "unrelated": TYPE + "error: stale output\n" + SYNTAX,
            "wrong basename": TYPE.replace("incremental", "other-incremental") + SYNTAX,
            "another project": TYPE + SYNTAX.replace("incremental", "old/incremental"),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, text in bad.items():
                with self.subTest(name=name), patch.object(cases, "native") as native:
                    native.side_effect = AssertionError("tried to run output after bad diagnostics")

                    def completed(*args, **kwargs):
                        return SimpleNamespace(stderr=text)

                    with self.assertRaises(ValueError):
                        cases.compiler(root, root, completed)
                    native.assert_not_called()

    def test_locations_use_the_current_project(self):
        folder = Path("/project Ω/working copy")
        expected = [("expected `u32`, found `bool`", "1:26")]
        error = TYPE.replace("incremental.rt", "src/main.rt")
        summary = "error: could not compile `sample`\n"
        for location in ("src/main.rt", str(folder / "src/main.rt")):
            with self.subTest(valid=location):
                cases.diagnostics(error.replace("src/main.rt", location) + summary, folder,
                                  "src/main.rt", expected, cargo=True)
        for text in (error.replace("src/", "other-src/"), error.replace("src/", "/another/src/"),
                     error + error, summary + error, error + summary + summary,
                     error.replace("1:26", "1:25"), error.replace(" -->", " note\n -->")):
            with self.subTest(invalid=text), self.assertRaises(ValueError):
                cases.diagnostics(text, folder, "src/main.rt", expected, cargo=True)

    def test_warnings_and_error_summaries_can_separate_the_two_edits(self):
        expected = [("expected `u32`, found `bool`", "1:26"), ("expected an expression", "1:21")]
        text = "note: nothing was proved\n" + TYPE + "found 1 error\n" + SYNTAX
        cases.diagnostics(text, Path("/project"), "incremental.rt", expected)
        with self.assertRaises(ValueError):
            cases.diagnostics(text + "error: could not compile `sample`\n", Path("/project"),
                              "incremental.rt", expected)
