# SPDX-License-Identifier: Apache-2.0
"""Portable reference checks and failure controls for the expanded profile."""
from dataclasses import dataclass
from hashlib import sha256
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential as diff


def c_words(cases):
    """Check Python's reference with unsigned C operations at the actual word width."""
    source = ['#include <inttypes.h>', '#include <stdio.h>']
    for width in (32, 64):
        ty = f"uint{width}_t"
        source.append(f"""
static {ty} route{width}({ty} x, {ty} y, {ty} bits) {{
    for (; bits; bits /= 2) {{
        if (bits % 2) {{
            if (x == y) return ~y;
            x = y ^ (x / 2);
        }} else if (x <= y) {{
            x = (x << 1) | (x >> {width - 1});
        }} else {{
            x = ~(x ^ y);
        }}
    }}
    return x;
}}
""")
    source.append("int main(void) {")
    for case in cases:
        width = case.width
        lit = f"UINT{width}_C"
        source.append(f"{{ uint{width}_t x = {lit}({case.x}), y = {lit}({case.y});")
        for op, n in case.steps:
            operand = f"{lit}({n})"
            if op == "route":
                source.append(f"x = route{width}(x, y, {operand});")
            elif op in ("==", "!=", "<", ">=", ">", "<="):
                source.append(f"x = x {op} y ? x ^ {operand} : ~(x ^ y);")
            elif op in ("^", "&", "|", "<<", ">>", "/", "%"):
                source.append(f"x {op}= {operand};")
            else:
                raise AssertionError(op)
        source.append('printf("%" PRIu64 "\\n", (uint64_t)x); }')
    source.append("return 0; }")
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "words"
        subprocess.run(["cc", "-std=c11", "-Wall", "-Werror", "-O0", "-x", "c", "-", "-o", exe],
                       input="\n".join(source), text=True, check=True, timeout=90)
        return [int(n) for n in subprocess.check_output([exe], text=True, timeout=10).splitlines()]


@dataclass(frozen=True)
class Mutation:
    case: diff.Case
    old: str
    new: str
    expected: int

    @property
    def index(self):
        return self.case.index

    def source(self, fault=False):
        source = self.case.source()
        if fault or source.count(self.old) != 1:
            raise ValueError(f"invalid control for {self.old}")
        return source.replace(self.old, self.new)


def mutations():
    for width in (32, 64):
        high = 1 << (width - 1)
        # 201 means neither expected value nor decoy. The last control changes
        # only the highest bit, so it must trigger the explicit decoy (202).
        changes = [
            (high, high, ("route", 2), f"value >> {width-1}", f"value >> {width-2}"),
            (high, high, ("route", 3), "return !pivot;", "return pivot;"),
            (high, high, ("route", 0), "let mut value = start;", "let mut value = !start;"),
            (high + 9, 7, ("/", 7), "v0 / 7", "v0 % 7"),
            (high + 9, 7, ("%", 7), "v0 % 7", "v0 / 7"),
            (high, high, ("<=", 5), "v0 <= y", "v0 < y"),
            (high, high, (">", 5), "v0 > y", "v0 >= y"),
        ]
        for i, (x, y, step, old, new) in enumerate(changes, width):
            yield Mutation(diff.Case(i, width, x, y, (step,)), old, new, 201)
        case = diff.Case(2 * (width - 1), width, high, high, (("^", 0),))
        yield Mutation(case, "v0 ^ 0", f"v0 ^ {high}", 202)


def check_mutations():
    """Run the original and then the changed sources with a reviewed Mac candidate."""
    import argparse
    import platform
    import manifest
    import rattle_macos_archive as archive

    parser = argparse.ArgumentParser(description=check_mutations.__doc__)
    parser.add_argument("--controls", type=Path, required=True, metavar="ARCHIVE")
    parser.add_argument("--candidate", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    args = parser.parse_args()
    spec = manifest.read(args.candidate)
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("native Apple silicon only")
    controls = list(mutations())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        kit = archive.unpack(args.controls.resolve(), work, spec["archive_sha256"])
        report = archive.inspect_package(kit, spec["commit"])
        report["archive_sha256"] = spec["archive_sha256"]
        manifest.check_identity(report, spec)
        env = diff.clean_environment(work)
        for mode in diff.MODES:
            good = diff.session(kit, work, env, mode, [m.case for m in controls])
            bad = diff.session(kit, work, env, mode, controls)
            for m, (before, _), (after, _) in zip(controls, good, bad, strict=True):
                if before != m.case.expected_exit or after != m.expected:
                    raise ValueError(f"{mode} u{m.case.width} {m.old}: statuses {before}, {after}")
            print(f"PASS {mode}: {len(controls)} original cases and {len(controls)} detected changes")


class BatchOrder(unittest.TestCase):
    def test_delayed_first_session_keeps_its_place_and_edit_history(self):
        cases = list(range(3 * diff.BATCH + 1))
        later = threading.Event()

        def compile_batch(group):
            if group[0] == 0:
                self.assertTrue(later.wait(10))
            else:
                later.set()
            return tuple(group)

        actual = list(diff._batches(cases, 2, compile_batch))
        serial = list(diff._batches(cases, 1, tuple))
        self.assertEqual(actual, serial)
        self.assertEqual([len(batch) for _, batch in actual], [16, 16, 16, 1])
        self.assertEqual([i for _, batch in actual for i in batch], cases)

    def test_a_failed_session_stops_the_next_window(self):
        seen = []
        def fail(group):
            seen.append(group[0])
            if group[0] == diff.BATCH:
                raise RuntimeError("refused")

        with self.assertRaisesRegex(RuntimeError, "refused"):
            list(diff._batches(list(range(64)), 2, fail))
        self.assertEqual(sorted(seen), [0, diff.BATCH])

    def test_invalid_job_counts_never_launch_the_compiler(self):
        for count in (0, -1, 7, 2.5, True):
            with self.assertRaisesRegex(ValueError, "sessions"):
                list(diff._batches([1], count, self.fail))

    def test_run_rejects_bad_jobs_before_the_control_build(self):
        for jobs in (0, -1, 7, 2.5, True):
            with self.subTest(jobs=jobs), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                with mock.patch.object(diff, "session") as session:
                    with self.assertRaisesRegex(ValueError, "sessions"):
                        diff.run(root, root, root, jobs=jobs)
                    session.assert_not_called()


class ExtendedCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = list(diff.corpus(diff.EXPANDED))

    def test_every_word_matches_a_separate_c_program(self):
        self.assertEqual(c_words(self.cases), [case.reference() for case in self.cases])

    def test_frozen_programs_and_distinct_edits(self):
        sources = [case.source() for case in self.cases]
        self.assertEqual(len(sources), 2048)
        self.assertEqual(len(set(sources)), 2048)
        self.assertEqual(self.cases[:256], list(diff.corpus()))
        for count, digest in (
            (256, "0c0ed8c234018be5bae1ef0465c85b58e199e15ccf368c214a51b6501478ee98"),
            (2048, "64f3b89b3ac946b39a7641a18b0510b9a9f0909ff63cc818cc21db715ae32e4b"),
        ):
            self.assertEqual(sha256("".join(sources[:count]).encode()).hexdigest(), digest)
        for start in range(0, len(self.cases), diff.BATCH):
            edits = self.cases[start:start + diff.BATCH]
            self.assertEqual(len({case.expected_exit for case in edits}), 16)

    def test_each_mutation_changes_just_one_line(self):
        controls = list(mutations())
        self.assertEqual(len(controls), 16)
        self.assertEqual(len({c.case.expected_exit for c in controls}), 16)
        for changed in controls:
            before = changed.case.source().splitlines()
            after = changed.source().splitlines()
            self.assertEqual(len(before), len(after))
            self.assertEqual(sum(a != b for a, b in zip(before, after)), 1)

    def test_new_operations_and_defined_inputs(self):
        for width in (32, 64):
            group = [c for c in self.cases if c.width == width]
            self.assertEqual(len(group), 1024)
            self.assertTrue({"/", "%", ">", "<=", "route"} <= {c.steps[-1][0] for c in group})
            for case in group:
                self.assertLess(case.reference(), 1 << width)
                self.assertGreaterEqual(case.reference(), 0)
                for op, k in case.steps:
                    self.assertGreaterEqual(k, 0)
                    self.assertLess(k, width if op in ("<<", ">>") else 1 << width)
                    if op in ("/", "%"):
                        self.assertGreater(k, 0)

    def test_zero_iterations_and_early_returns(self):
        for width in (32, 64):
            high = 1 << (width - 1)
            self.assertEqual(diff.route(high, high, 0, width), high)
            self.assertEqual(diff.route(high, high, 3, width), high - 1)
            self.assertEqual(diff.route(high, high, 2, width), high)
            self.assertEqual(diff.route(9, 5, 1, width), 1)

    def test_unknown_profile_fails_before_compilation(self):
        with self.assertRaisesRegex(ValueError, "unknown differential profile"):
            diff.run(None, None, None, count=2047)

    def test_reducer_requires_a_final_replay(self):
        case = self.cases[259]
        seen = set()

        def once(trial):
            if trial in seen:
                return False
            seen.add(trial)
            return True

        self.assertIsNone(diff.reduce_steps(case, once))
        reduced = diff.reduce_steps(case, lambda trial: ("route", 3) in trial.steps)
        self.assertEqual(reduced.steps, (("route", 3),))
        self.assertIn("fn route(", reduced.source())

    def test_incremental_reply_cannot_pass_with_bad_or_partial_output(self):
        ready = ([True], [], [])
        with mock.patch.object(diff.select, "select", return_value=ready):
            self.assertFalse(diff._expect_ok(io.BytesIO(b"ok")))
            self.assertFalse(diff._expect_ok(io.BytesIO(b"failed\n")))
            self.assertTrue(diff._expect_ok(io.BytesIO(b"ok\n")))
        with mock.patch.object(diff.select, "select", side_effect=[ready, ([], [], [])]):
            with self.assertRaises(TimeoutError):
                diff._expect_ok(io.BytesIO(b"o"))


if __name__ == "__main__":
    if "--controls" in sys.argv[1:]:
        check_mutations()
    else:
        unittest.main()
