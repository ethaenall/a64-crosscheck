# SPDX-License-Identifier: Apache-2.0
"""Check the BL recorder protocol on any host, without invoking a compiler."""

from pathlib import Path
import struct
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run


def sample(control=False, change=None):
    data = bytearray()
    for flags in range(16):
        raw = flags << 28
        returned = raw & 0xb0000000 if control else raw
        row = [flags, raw, raw, returned, 4, 16, 0x94000004]
        if change and flags == change[0]:
            row[change[1]] = change[2]
        data.extend(struct.pack("<7Q", *row))
    return subprocess.CompletedProcess([], int(control), bytes(data), b"")


class Probe(unittest.TestCase):
    def test_both_builds(self):
        with patch.object(run.sys, "platform", "linux"), \
             patch.object(run.sys, "byteorder", "little"), \
             patch.object(run.platform, "machine", return_value="aarch64"), \
             patch.object(run.subprocess, "run", side_effect=[None, sample(), None, sample(True)]):
            report = run.run()
        self.assertEqual(report["word"], "94000004")
        self.assertEqual((report["target_delta"], report["link_delta"]), (16, 4))
        self.assertEqual(report["changed_inputs"], [4, 5, 6, 7, 12, 13, 14, 15])
        for row in report["preserved"]:
            self.assertEqual(row["input"], row["returned"])
        self.assertEqual(report["clear_z"][-1],
                         dict(input=15, before=15, entry=15, returned=11))

    def test_wrong_host_does_not_launch_a_compiler(self):
        with patch.object(run.platform, "machine", return_value="x86_64"), \
             patch.object(run.subprocess, "run") as launch:
            with self.assertRaisesRegex(ValueError, "ARM64"):
                run.run()
            launch.assert_not_called()

    def test_complete_ordered_records_required(self):
        valid = sample().stdout
        for data in (b"", valid[:-1], valid + b"\0", valid + valid,
                     sample(change=(3, 0, 2)).stdout):
            result = sample()
            result.stdout = data
            with self.assertRaises(ValueError):
                run.observations(result, False)

    def test_every_single_bit_error_is_rejected(self):
        for control in (False, True):
            result = sample(control)
            raw = bytearray(result.stdout)
            for bit in range(8 * len(raw)):
                byte, offset = divmod(bit, 8)
                raw[byte] ^= 1 << offset
                result.stdout = bytes(raw)
                with self.assertRaises(ValueError, msg=f"control={control}, bit={bit}"):
                    run.observations(result, control)
                raw[byte] ^= 1 << offset

    def test_unwritten_zero_or_invalid_raw_bits(self):
        for column in range(1, 7):
            with self.subTest(column=column), self.assertRaises(ValueError):
                run.observations(sample(change=(0, column, 2**64 - 1)), False)
        with self.assertRaises(ValueError):
            run.observations(sample(change=(0, 2, 1)), False)

    def test_wrong_link_target_or_instruction(self):
        for column, value in ((4, 8), (5, 12), (6, 0x94000005)):
            with self.subTest(column=column), self.assertRaises(ValueError):
                run.observations(sample(change=(15, column, value)), False)

    def test_control_must_clear_only_z_after_entry(self):
        for change in ((15, 2, 11 << 28), (15, 3, 15 << 28), (15, 3, 7 << 28),
                       (0, 3, 4 << 28)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                run.observations(sample(True, change), True)
        with self.assertRaises(ValueError):
            run.observations(sample(True), False)

    def test_exit_and_stderr_count_too(self):
        for control in (False, True):
            for status in (1 - int(control), 2, -4):
                result = sample(control)
                result.returncode = status
                with self.assertRaises(ValueError):
                    run.observations(result, control)
            result = sample(control)
            result.stderr = b"unexpected diagnostic"
            with self.assertRaises(ValueError):
                run.observations(result, control)


if __name__ == "__main__":
    unittest.main()
