# SPDX-License-Identifier: Apache-2.0
"""Compatibility with the original A64Test.Functions observation protocol."""
import subprocess
import unittest
from pathlib import Path
from unittest.mock import patch

from a64check import corpus, models, spec


class Calls(unittest.TestCase):
    def test_single_call_in_shared_recording(self):
        sample = corpus.replay(Path(__file__).parents[1] / "a64check/sample.json")
        call = sample.programs[15]
        self.assertEqual(call.ops, "c")
        self.assertEqual(call.words, spec.encode("c"))
        self.assertEqual(call.words[2], 0x94000004)
        self.assertEqual(len(call.trials), 32)
        self.assertEqual({row.args[2] for row in call.trials}, set(range(16)))
        for row in call.trials:
            x, y, flags, sp, fp, lr = row.args
            self.assertEqual(row.want, ((x + y) % 2**64, y, flags, sp, fp, lr, lr, 7))

    def test_original_workload(self):
        plan = corpus.Plan(23, 512, 256, "calls")
        programs, groups = plan.generate()
        self.assertEqual(programs[:11], ["", "a", "s", "x", "f", "t", "m", "c", "cc", "c"*32, "acscxfcmt"])
        self.assertEqual(sum(len(p) + 1 + p.count("c") * 5 for p in programs) * 256, 5070080)
        self.assertEqual(groups[0][1], (0, 1, 1))
        self.assertEqual(groups[0][35], (0xaaaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa, 3))

    def test_original_oracle_fields_and_required_summary(self):
        batch = corpus.collect(corpus.Plan(23, 1, 2, "calls"), hardware=False)
        with patch.object(models.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, b"1 functions, 2 cases, 2 model steps: all agree\n")
            models.check_foundation(Path("fixture"), batch)
            self.assertEqual(run.call_args.kwargs["input"],
                             b"- 2 4194304 3596551104\n"
                             b"0 0 0 8388608 8388864 2097152 0 0 8388608 8388864 2097152 0\n"
                             b"0 1 1 8388608 8388864 2097152 0 1 8388608 8388864 2097152 268435456\n")
            for status, output in ((0, b""), (1, run.return_value.stdout),
                                   (0, b"1 functions, 1 cases, 1 model steps: all agree\n")):
                run.return_value = subprocess.CompletedProcess([], status, output)
                with self.assertRaises(RuntimeError):
                    models.check_foundation(Path("fixture"), batch)

    def test_mixed_profile_cannot_run_original_oracle(self):
        with self.assertRaises(ValueError):
            models.check_foundation(Path("fixture"), corpus.replay(Path(__file__).parents[1]/"a64check/sample.json"))
