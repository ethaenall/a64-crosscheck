# SPDX-License-Identifier: Apache-2.0
"""Fast tests for proof inventory, patch boundaries and rejected-control checks."""
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import contracts
else:
    import contracts


class ContractsTests(unittest.TestCase):
    def test_inventory(self):
        names = [name for name, _, _ in contracts.all_layouts()]
        self.assertEqual(len(names), 118)
        self.assertEqual(len(set(names)), len(names))
        self.assertNotIn("lsl_imm", names)
        self.assertEqual(len(contracts.CONSTANTS), 5)
        self.assertEqual({name for name, _, _ in contracts.signed_layouts()}, {
            "b_rel", "bl_rel", "b_cond", "cbz", "cbnz", "adr", "ldur", "stur",
            "stp_pre", "ldp_post", "stp_off", "ldp_off",
        })

    def test_patch_boundaries(self):
        original = """fn mask_signed(bits: u32, v: i64) -> u32 {
    let mask = if bits >= 32 {
        u32::MAX
    } else {
        1u32.wrapping_shl(bits).wrapping_sub(1)
    };
    (v as u32) & mask
}"""
        fixture = "// untouched\n" + original + "\n// 63u32.wrapping_sub(s)\n"
        repaired = contracts.corrected(fixture)
        self.assertTrue(repaired.startswith("// untouched\n"))
        self.assertTrue(repaired.endswith("// 63u32.wrapping_sub(s)\n"))
        self.assertIn("(v & (mask as i64)) as u32", repaired)
        self.assertIn("(v as u32) & mask", contracts._old_cast(fixture))
        for unexpected in (repaired, original + original, original.replace("u32::MAX", "7")):
            with self.assertRaises(ValueError):
                contracts.corrected(unexpected)

    def test_positive_requires_fresh_logic_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            def success(*_, cwd, **kwargs):
                (cwd / "encoder").touch()
                (cwd / "proof").mkdir()
                (cwd / "proof/encoder.theorem").write_bytes(b"x")
                output = "logic cache reused\ntheorem PROVED\nVERDICT PASSED"
                return subprocess.CompletedProcess([], 0, stdout=output)

            with patch.object(contracts.subprocess, "run", side_effect=success):
                with self.assertRaisesRegex(RuntimeError, "logic cache reused"):
                    contracts._check(folder, folder, "positive", "", "")

    def test_unrelated_error_is_not_a_negative_control(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for idx, output in enumerate((
                "error: type error\nfound 1 error\n",
                "\nerror: the goal does not follow\nfound 1 error\nrattle theorem failed with exit code 1",
                "\nerror: the goal does not follow\nadd_reg-returns known\nfound 2 errors\n",
            )):
                failure = subprocess.CompletedProcess([], 1, stdout=output)
                with patch.object(contracts.subprocess, "run", return_value=failure):
                    with self.assertRaisesRegex(RuntimeError, "expected goal"):
                        contracts._check(folder, folder, str(idx), "", "", ("add_reg-returns known",))


if __name__ == "__main__":
    unittest.main()
