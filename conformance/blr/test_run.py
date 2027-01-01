# SPDX-License-Identifier: Apache-2.0
"""Exercise the BLR reader on any host without compiling or running A64 code."""

from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run

FIRST = [(3, 7, 9)]


def sample(cases=FIRST, base=0x4000, sp=0x9000):
    # Independent fixture from the linked images. The outer BLR resumes
    # ten instructions before the first template.
    lr = base - 40
    raw = bytearray(struct.pack("<QQ", base, lr))
    for adr, call in ((0x100000B0, 0xD63F0200), (0x100000BE, 0xD63F03C0),
                      (0x100000BE, 0x94000001)):
        raw.extend(struct.pack("<9I", 0xA9BF7BFD, 0x910003FD, adr, call, 0x8B010000,
                               0xA8C17BFD, 0xD65F03C0, 0x8B1E0000, 0xD65F03C0))
    for x, y, f in cases:
        for link, ip in ((base + 16, base + 28), (base + 52, 0x1553), (0, 0x1553)):
            raw.extend(struct.pack("<14Q", x, y, f << 28, sp, sp + 16, lr,
                                   (x + link + y) % 2**64, y, f << 28, sp, sp + 16, lr,
                                   0x1553, ip))
    return subprocess.CompletedProcess([], 0, raw, b"")


class Probe(unittest.TestCase):
    def test_reports_ignore_addresses_and_check_wrapped_results(self):
        cases = FIRST + [(2**64 - 1, 5, 15), (0, 0, 0)]
        report = run.validate(sample(cases), cases)
        self.assertEqual(report, run.validate(sample(cases, 0x100000, 0x200000), cases))
        self.assertEqual(report["pairs_differing_only_in_x0"], 3)
        self.assertEqual(report["nzcv"], [0, 9, 15])
        for name, call in [("blr16", "d63f0200"), ("blr30", "d63f03c0"), ("skip", "94000001")]:
            image = report["by_function"][name]
            self.assertEqual((image["verified"], image["words"][3]), (3, call))

    def test_every_single_bit_in_header_words_and_rows(self):
        result = sample()
        for bit in range(len(result.stdout) * 8):
            pos, offset = divmod(bit, 8)
            result.stdout[pos] ^= 1 << offset
            with self.assertRaises(ValueError, msg=f"bit {bit}"):
                run.validate(result, FIRST)
            result.stdout[pos] ^= 1 << offset

    def test_link_first_bug_is_not_a_normal_return(self):
        result = sample()
        # Substitute only the BL .+4 result under the real BLR X30 header.
        struct.pack_into("<Q", result.stdout, 124 + 112 + 6 * 8, 10)
        with self.assertRaisesRegex(ValueError, "blr30, case 0: wrong X0"):
            run.validate(result, FIRST)

    def test_reordered_replayed_and_malformed_records(self):
        cases = FIRST + [(8, 13, 0)]
        data = sample(cases).stdout
        for broken in (b"", data[:-1], data + b"x", sample(FIRST * 2).stdout,
                       sample(cases[::-1]).stdout, sample(cases, sp=0).stdout,
                       sample(cases, sp=17).stdout, sample(cases, base=41).stdout):
            with self.assertRaises(ValueError):
                run.validate(subprocess.CompletedProcess([], 0, broken, b""), cases)
        invalid = [(3, 7, 16)]
        with self.assertRaises(ValueError):
            run.validate(sample(invalid), invalid)

    def test_exit_and_stderr_are_part_of_the_protocol(self):
        for status, error in ((1, b""), (-4, b""), (0, b"unexpected")):
            result = sample()
            result.returncode, result.stderr = status, error
            with self.assertRaises(ValueError):
                run.validate(result, FIRST)

    def test_count_and_schedule(self):
        self.assertEqual(run.inputs(1), FIRST)
        cases = run.inputs(65536)
        digest = sha256()
        for x, y, flags in cases:
            digest.update(f"{x} {y} {flags}\n".encode("ascii"))
        self.assertEqual(digest.hexdigest(),
                         "d3a7add9a90025f217c56ba08de5870075825b8cdccde9c938bbac9c8bc88179")
        self.assertEqual(len(set(cases)), 65536)
        self.assertEqual(len(cases), 65536)
        self.assertEqual(cases[:4096], run.inputs(4096))
        self.assertEqual({f for _, _, f in cases}, set(range(16)))
        for invalid in (0, -1, 65537):
            with self.assertRaises(ValueError):
                run.inputs(invalid)

    def test_unsupported_host_does_not_launch_a_compiler(self):
        with patch.object(run.platform, "machine", return_value="x86_64"), \
             patch.object(run.subprocess, "run") as launch:
            with self.assertRaisesRegex(ValueError, "ARM64"):
                run.run()
            launch.assert_not_called()


if __name__ == "__main__":
    unittest.main()
