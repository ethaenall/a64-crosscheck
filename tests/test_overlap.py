# SPDX-License-Identifier: Apache-2.0
import tempfile
import unittest
from pathlib import Path

from a64check.corpus import Plan, collect
from tools.overlap import compare


class Overlap(unittest.TestCase):
    def test_match_by_words_inputs_and_flags_independent_of_row_number(self):
        with tempfile.TemporaryDirectory() as directory:
            small, large, earlier = [Path(directory) / name for name in ("a", "b", "c")]
            for path, plan in ((small, Plan(23, 2, 1)), (large, Plan(23, 3, 2)),
                               (earlier, Plan(23, 3, 1, "calls"))):
                path.write_bytes(collect(plan, hardware=False).portable())
            # Both smaller images reappear. Calls uses identical first operands
            # for all three images but different flags on the ADD and SUB.
            self.assertEqual(compare([small, large], earlier), {
                "cases": 8, "distinct_images": 3, "distinct_cases": 6,
                "repeats": 2, "shared_with_baseline": 1, "outside_baseline": 5,
            })
            self.assertEqual(compare([large, large], None), {
                "cases": 12, "distinct_images": 3, "distinct_cases": 6, "repeats": 6,
            })
