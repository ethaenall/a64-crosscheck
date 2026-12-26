# SPDX-License-Identifier: Apache-2.0
"""Cross-check Python's unsigned reference with Clang and test the reduction and input guards."""
import subprocess
import tempfile
import unittest
from pathlib import Path
from differential import Case, COND, OPS, corpus, reduce_steps
import rattle_macos_archive as archive


def clang_results(cases):
    code = ['#include <stdio.h>', '#include <stdint.h>', '#include <inttypes.h>', 'int main(void) {']
    for case in cases:
        t = f'uint{case.width}_t'
        def c(n):
            return f'UINT{case.width}_C({n})'
        code.append('{ ' + t + f' a = {c(case.x)}, b = {c(case.y)}; (void)b;')
        for op, rhs in case.steps:
            if op in COND:
                code.append(f'if (a {op} b) a ^= {c(rhs)}; else a = ~a ^ b;')
            elif op in OPS:
                code.append(f'a {op}= {c(rhs)};')
            else:
                raise AssertionError(op)
        code.append('printf("%" PRIu64 "\\n", (uint64_t)a); }')
    code.append('return 0; }')
    with tempfile.TemporaryDirectory() as t:
        program = Path(t) / 'reference'
        subprocess.run(['cc', '-std=c11', '-Wall', '-Werror',
                        '-O0', '-x', 'c', '-', '-o', program],
                       input='\n'.join(code), text=True, timeout=45, check=True)
        lines = subprocess.check_output([program], text=True, timeout=10).splitlines()
    return [int(s) for s in lines]


class Differential(unittest.TestCase):
    def test_native_c_and_python_agree_on_all_reference_words(self):
        cases = list(corpus())
        self.assertEqual([c.reference() for c in cases], clang_results(cases))

    def test_required_coverage(self):
        cases = list(corpus())
        self.assertEqual(len(cases), 256)
        self.assertEqual(len({c.source() for c in cases}), 256)
        self.assertEqual(cases, list(corpus()))
        for w in (32, 64):
            group = [c for c in cases if c.width == w]
            self.assertEqual(len(group), 128)
            self.assertEqual({op for c in group for op, _ in c.steps}, set(COND) | set(OPS))
            self.assertTrue(all(0 <= c.reference() < 2**w for c in group))
            for op in ('<<', '>>'):
                counts = {k for c in group for kind, k in c.steps if kind == op}
                self.assertTrue({0, 1, w-1} <= counts <= set(range(w)))
        for a, b in zip(cases, cases[1:]):
            self.assertNotEqual(a.expected_exit, b.expected_exit)

    def test_reducer_keeps_the_cause(self):
        sample = list(corpus())[9]
        trigger = (">>", 17)
        setup = ("^", 1 << 63)
        minimal = reduce_steps(sample, lambda c: trigger in c.steps and setup in c.steps)
        self.assertEqual(minimal.steps, (setup, trigger))
        self.assertIsNone(reduce_steps(sample, lambda c: False))
        self.assertEqual(reduce_steps(sample, lambda c: True).steps, ())

    def test_control_changes_one_shift_only(self):
        case = list(corpus())[9]
        self.assertIn(' >> 17;', case.source())
        self.assertEqual(case.source().replace(' >> 17;', ' >> 16;'), case.source(True))

    def test_top_bits_and_wrap(self):
        for width in (32, 64):
            top = 1 << (width - 1)
            self.assertEqual(Case(1, width, top, 0, (("<<", 1),)).reference(), 0)
            self.assertEqual(Case(1, width, top, 0, ((">>", width-1),)).reference(), 1)
            self.assertEqual(Case(1, width, top, top, (("<", 0),)).reference(), (top << 1)-1)

    def test_unreviewed_archive_stops_before_unpack(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            file = root / 'wrong.tar.gz'
            file.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'SHA-256 mismatch'):
                archive.unpack(file, root, 'a'*64)
            self.assertEqual(list(root.iterdir()), [file])


if __name__ == '__main__':
    unittest.main()
