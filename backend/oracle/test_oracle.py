# SPDX-License-Identifier: Apache-2.0
"""Fast checks for the assembler input schedule and strict MIR controls."""
import subprocess
import sys
import tempfile
import unittest

if __package__:
    from . import assembler, native
else:
    import assembler
    import native


class AssemblerTests(unittest.TestCase):
    @unittest.skipUnless(sys.platform == "darwin", "requires Apple's ARM64 assembler")
    def test_exclusive_store_registers(self):
        cmd = ["/usr/bin/cc", "-arch", "arm64", "-c", "-x", "assembler", "-", "-o", "test.o"]
        with tempfile.TemporaryDirectory() as work:
            for suffix, r in (("b", "w"), ("h", "w"), ("", "w"), ("", "x")):
                for args, valid in (
                    (f"w5, {r}6, [x7]", True),
                    (f"w5, {r}6, [x6]", True),
                    (f"wzr, {r}6, [sp]", True),
                    (f"w5, {r}5, [x7]", False),
                    (f"w5, {r}6, [x5]", False),
                    (f"wzr, {r}zr, [x7]", False),
                ):
                    asm = f"stlxr{suffix} {args}"
                    with self.subTest(asm=asm):
                        result = subprocess.run(cmd, input=f".text\n{asm}\n", cwd=work,
                                                text=True, capture_output=True, timeout=30)
                        self.assertEqual(result.returncode, 0 if valid else 1, result.stderr)
                        if not valid:
                            self.assertIn("unpredictable STXR instruction", result.stderr)
                            self.assertIn(asm, result.stderr.splitlines())

    @unittest.skipUnless(sys.platform == "darwin", "requires Apple's ARM64 assembler")
    def test_immediate_boundaries(self):
        # Large unaligned LDR offsets cannot silently become an unscaled LDUR.
        pairs = (
            ("adr x9, #{}", -1048576, -1048577),
            ("adr x9, #{}", 1048575, 1048576),
            ("str x9, [x2, #{}]", 32760, 32768),
            ("ldr x9, [x2, #{}]", 32760, 32759),
            ("stp x29, x30, [sp, #{}]!", -512, -520),
            ("ldp x29, x30, [sp], #{}", 504, 512),
            ("stp x29, x30, [sp, #{}]!", -8, -7),
            ("ldp x29, x30, [sp], #{}", 8, 7),
            ("ldurb w9, [x2, #{}]", -256, -257),
            ("sturh w9, [x2, #{}]", 255, 256),
            ("ldrsw x9, [x2, #{}]", 16380, 16384),
            ("ldrsh w9, [x2, #{}]", 8190, 8189),
            ("ldrsb x9, [x2, #{}]", 4095, 4096),
            ("str x9, [x2, #{}]!", -256, -257),
            ("ldr x9, [x2], #{}", 255, 256),
            ("tbz w0, #{}, #4", 31, 32),
            ("tbnz x0, #{}, #4", 63, 64),
            ("tbz w0, #31, #{}", -32768, -32772),
            ("tbnz x0, #63, #{}", 32764, 32768),
            ("cbz w0, #{}", -1048576, -1048580),
            ("cbnz x0, #{}", 1048572, 1048576),
            ("cbnz w0, #{}", 4, 3),
            ("tbz x0, #32, #{}", -4, -3),
            ("lsl x9, x0, #{}", 63, 64),
            ("ubfm x9, x0, #{}, #0", 63, 64),
            ("sbfm x9, x0, #0, #{}", 63, 64),
        )
        cmd = ["/usr/bin/cc", "-arch", "arm64", "-c", "-x", "assembler", "-", "-o", "test.o"]
        with tempfile.TemporaryDirectory() as work:
            for template, valid, invalid in pairs:
                for value in (valid, invalid):
                    asm = template.format(value)
                    with self.subTest(asm=asm):
                        result = subprocess.run(cmd, input=f".text\n{asm}\n", cwd=work,
                                                text=True, capture_output=True, timeout=30)
                        if value == valid:
                            self.assertEqual(result.returncode, 0, result.stderr)
                        else:
                            self.assertEqual(result.returncode, 1, result.stderr)
                            self.assertRegex(result.stderr, r":2:[0-9]+: error:")
                            self.assertIn(asm, result.stderr.splitlines())

    def test_schedule(self):
        forms = list(assembler._forms())
        self.assertEqual(len(forms), 8203)
        self.assertEqual(len({(name, tuple(args)) for name, args, _ in forms}), len(forms))
        self.assertEqual(len({name for name, _, _ in forms}), 124)
        self.assertEqual(sum(any(arg < 0 for arg in args) for _, args, _ in forms), 414)
        for name, bits in (("b_rel", 26), ("adr", 21), ("b_cond", 19),
                           ("ldur", 9), ("stp_pre", 7)):
            offsets = {args[-1] for key, args, _ in forms if key == name}
            half = 1 << (bits - 1)
            self.assertEqual((min(offsets), max(offsets)), (-half, half - 1))
        for name, field, size in (("csel", -1, 14), ("lsr_imm", -1, 64),
                                  ("casal", 0, 4), ("ldp_post", 2, 32)):
            self.assertEqual({args[field] for key, args, _ in forms if key == name}, set(range(size)))

    def test_malformed_readback(self):
        header = "reference.o:\n(__TEXT,__text) section\n"
        words = "0000000000000000 d65f03c0 d503201f\n"
        self.assertEqual(assembler._words(header + words, 2), [0xd65f03c0, 0xd503201f])
        for text in (words, header, header + words[:-5], header + words * 2,
                     header + words.replace("00 ", "04 "), header + words.replace("d6", "g6"),
                     header + words + "0000000000000008\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                assembler._words(text, 2)

    def test_exact_fault(self):
        diagnostic = ("faulted: LossyCast\n  thread 0, in enc::arm64::mask_signed at [3]\n"
                      "  thread 0, in enc::arm64::stp_pre at [1]")
        native._expect_cast(diagnostic, "stp_pre")
        for text in ("returned 1", diagnostic.replace("LossyCast", "Overflow"),
                     diagnostic.replace("stp_pre", "stp_off"), diagnostic.replace("mask_signed", "x")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                native._expect_cast(text, "stp_pre")

    def test_invalid_inputs(self):
        for kind, value in (("Width", 4), ("Cond", -1), ("bool", 2), ("u32", 2**32),
                            ("u32", -1), ("i64", -(2**63)-1), ("i64", 2**63), ("i64", True)):
            with self.subTest(kind=kind, value=value), self.assertRaises(ValueError):
                native._literal(kind, value)
        for source in ("missing", native._ORIGINAL * 2):
            with self.assertRaises(ValueError):
                native.candidate(source)


if __name__ == "__main__":
    unittest.main()
