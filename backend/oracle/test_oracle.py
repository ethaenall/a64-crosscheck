# SPDX-License-Identifier: Apache-2.0
"""Fast checks for the assembler input schedule and strict MIR controls."""
import unittest

if __package__:
    from . import assembler, native
else:
    import assembler
    import native


class AssemblerTests(unittest.TestCase):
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
