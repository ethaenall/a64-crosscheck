# SPDX-License-Identifier: Apache-2.0
"""Fast boundary checks for the source lift, test vectors and proof inputs."""
import hashlib
import struct
import subprocess
import unittest
from unittest.mock import patch

import bufcheck
import encoder
import kernel
import layouts
import movn
import reference
from oracle import assembler
from source import contracts


class LiftTests(unittest.TestCase):
    def parse(self, body, tail=""):
        # Only allow a synthetic empty prelude inside this test.
        with patch.object(encoder, "PRELUDE", hashlib.sha256(b"").hexdigest()):
            return encoder.parse(f"fn rd_rn(a: u32, b: u32) -> u32 {{ {body} }}\n{tail}")

    def test_operators_and_calls(self):
        fs = self.parse("a | b & 31 << 5", "pub fn foo(a: u32) -> u32 { rd_rn(a, 0) }")
        self.assertEqual(fs["rd_rn"].body, "(a ||| (b &&& (31#32 <<< 5)))")
        self.assertEqual(fs["foo"].body, "(rd_rn a 0#32)")
        self.assertTrue(fs["foo"].public)
        self.assertIn("def foo (a : BitVec 32)", encoder.translate(fs))

    def test_prefix_and_syntax(self):
        with self.assertRaisesRegex(ValueError, "review the changed"):
            encoder.parse("different prefix\nfn rd_rn(a: u32) -> u32 { a }")
        for expr in ("a << b", "b >> 32", "a ^ b", "a.other()", "other(a)", "mask_signed(a)",
                     "0x10000_0000", "4294967296u32", "a; b", "if a { b }", "let x = a;"):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                self.parse(expr)

    def test_no_unparsed_tail(self):
        for suffix in ("pub fn rd_rn(a: u32) -> u32 { a }", "pub fn f(a: i32) -> u32 { a }",
                       "pub fn f(a: u32, a: u32) -> u32 { a }", "unhandled", "pub const X: u32 = 4"):
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                self.parse("a", suffix)


class ReferenceTests(unittest.TestCase):
    def test_mutation_goals_belong_to_the_right_proof(self):
        case = "theorem stp_off := by\ntheorem fadd := by\n"
        names = {"stp_off", "fadd"}
        pair = "Challenge.lean:1:20: error: unsolved goals\n⊢ offset_words[0] = true\n"
        fp = "Challenge.lean:2:17: error: unsolved goals\n⊢ False\n⊢ False\n"
        kernel._check_failures(case, names, subprocess.CompletedProcess([], 1, fp + pair))
        for report in (pair.replace("[0]", "[1]") + fp, pair + fp + "⊢ False\n",
                       fp + fp, pair + fp.replace("unsolved goals", "unknown identifier")):
            with self.assertRaises(ValueError):
                kernel._check_failures(case, names, subprocess.CompletedProcess([], 1, report))

    def test_independent_inventories(self):
        rows = {key for key, _, _ in assembler._forms()}
        fields = set(layouts.SCHEMAS) | {"lsl_imm", "uxt", "sxt"}
        source = {k for k, _, _ in contracts.all_layouts()} | set(contracts.CONSTANTS) | {"lsl_imm"}
        self.assertEqual(len(rows), 124)
        self.assertEqual(rows, fields)
        self.assertEqual(source, rows)
        for name in fields:
            self.assertTrue(layouts.spec(name))

    def test_spec_width(self):
        for layout in ("0#27 rd:4", "0#27 rd:6", "16#4 0#28"):
            with self.subTest(layout=layout), self.assertRaises(ValueError):
                layouts.concat(layout)

    def test_exact_typed_literals(self):
        self.assertEqual(reference.literal("i64", -(1 << 63)), f"{1<<63}#64")
        self.assertEqual(reference.literal("i64", -1), f"{(1<<64)-1}#64")
        self.assertEqual(reference.literal("bool", 1), "true")
        for typ, value in (("u32", True), ("u32", -1), ("u32", 1<<32), ("Cond", 14),
                           ("Width", 4), ("i64", 1<<63), ("i64", -(1<<63)-1), ("bool", 2)):
            with self.subTest(typ=typ, value=value), self.assertRaises(ValueError):
                reference.literal(typ, value)

    def test_reject_truncated_or_duplicate_rows(self):
        rows = [(name, args, 0) for name, args, _ in assembler._forms()]
        for seq in (rows[:-1], rows[:-1] + rows[:1]):
            with self.assertRaisesRegex(ValueError, "missing or duplicate"):
                reference.assembled({}, seq)
        with self.assertRaisesRegex(ValueError, "incomplete"):
            reference.assembled({}, rows)

    def test_buffer_schedule(self):
        values = set(bufcheck._values())
        self.assertEqual(len(values), 64)
        self.assertEqual(len({tuple(bool((v >> i) & 65535) for i in range(0, 64, 16))
                          for v in values}), 16)
        self.assertEqual(bufcheck._expected(0, (1<<64)-1), [0x92800000])
        self.assertEqual(bufcheck._expected(9, 0), [0xd2800009])
        self.assertEqual(bufcheck._expected(2, 0x0001000000020000), [0xd2a00042, 0xf2e00022])
        with self.assertRaises(ValueError):
            bufcheck._extract("    pub fn load_imm() {\n    }\n")

    def test_deep_stack_offsets(self):
        rows = list(bufcheck._stack_cases())
        self.assertEqual(len(rows), 44)
        for i, width in enumerate(("B8", "B16", "B32", "B64")):
            cases = {(frame, base, off): want for w, frame, base, off, want in rows if w == width}
            page = (4096 << i) + 272
            self.assertEqual(cases[512, "FP", -264], 248 >> i)
            self.assertEqual(cases[512, "FP", -512], 0)
            self.assertEqual(cases[page, "FP", -272 - (1 << i)], 4095)
            self.assertIsNone(cases[page, "FP", -272])
            self.assertIsNone(cases[512, "FP", -513])
            self.assertIsNone(cases[512, "X9", -264])
            self.assertIsNone(cases[512, "FP", -256])
            self.assertEqual(cases[512, "FP", -257], None if i else 255)

    def test_movn_wrong_last_result(self):
        data = bytearray(4 * 65536 * 8)
        for i in range(len(data) // 8):
            lane, imm = divmod(i, 65536)
            struct.pack_into("<Q", data, i*8, (1<<64) - 1 - (imm << (lane * 16)))
        movn.verify_results(data)
        data[-1] ^= 1
        with self.assertRaisesRegex(ValueError, "lane 3, immediate 65535"):
            movn.verify_results(data)
        with self.assertRaisesRegex(ValueError, "count"):
            movn.verify_results(data[:-8])


class FixupTests(unittest.TestCase):
    def test_linked_addresses_and_rejections(self):
        import linkcheck
        cases = list(linkcheck._cases())
        words = [linkcheck._expected(r) for r in cases]
        self.assertEqual(len(set(cases)), 202)
        self.assertEqual(words.count(0), 112)
        self.assertEqual(words[-3:], [0x140000a8, 0x940001d7, 0x17fffec7])
        self.assertEqual(words[-6:-3], words[-3:])
        for row, word in zip(cases, words):
            if not word:
                continue
            start, emitted, index, target, link = row
            self.assertEqual(word >> 26, 37 if link else 5)
            scaled = ((word & 0x3ffffff) ^ 0x2000000) - 0x2000000
            self.assertEqual((start + emitted + 4 * (index + scaled)) % 2**64, target)
