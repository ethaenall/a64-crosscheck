# SPDX-License-Identifier: Apache-2.0
"""Deterministic unsigned expression checks on the actual packaged compiler."""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import json
import operator
import random
import select
import struct
import subprocess
import tempfile
from rattle_macos_archive import clean_environment

ORIGINAL = 256
EXPANDED = 2048
BATCH = 16
SEED = 0xA64DECAF
MODES = {"baseline": ["--baseline"], "optimized": ["-O3", "--whole-program", "--no-fallback"],
         "incremental": ["--incremental"]}
OPS = {"^": operator.xor, "&": operator.and_, "|": operator.or_,
       "<<": operator.lshift, ">>": operator.rshift}
COND = {"<": operator.lt, ">=": operator.ge, "==": operator.eq, "!=": operator.ne}


ARITHMETIC = {"/": operator.floordiv, "%": operator.mod}
COMPARE = {**COND, ">": operator.gt, "<=": operator.le}


def route(value, pivot, bits, width):
    """Reference for the bounded helper, consuming the low bit first."""
    mask = (1 << width) - 1
    for i in range(bits.bit_length()):
        if (bits >> i) & 1:
            if value == pivot:
                return mask ^ pivot
            value = (value >> 1) ^ pivot
        elif value > pivot:
            value = (mask ^ value) ^ pivot
        else:
            value = ((value * 2) & mask) | (value >> (width - 1))
    return value


def route_source(width):
    ty = f"u{width}"
    return f"""fn route(start: {ty}, pivot: {ty}, bits: {ty}) -> {ty} {{
    let mut value = start;
    let mut rest = bits;
    while rest != 0{ty} {{
        if (rest & 1{ty}) == 0{ty} {{
            if value > pivot {{
                value = (!value) ^ pivot;
            }} else {{
                value = (value << 1) | (value >> {width - 1});
            }}
        }} else {{
            if value == pivot {{ return !pivot; }}
            value = (value >> 1) ^ pivot;
        }}
        rest = rest >> 1;
    }}
    value
}}"""


@dataclass(frozen=True)
class Case:
    index: int
    width: int
    x: int
    y: int
    steps: tuple[tuple[str, int], ...]

    @property
    def expected_exit(self):
        # Adjacent edits have different return codes, even if both expressions yield zero.
        return 1 + self.index % 118

    def reference(self):
        mask = (1 << self.width) - 1
        result = self.x
        for op, k in self.steps:
            if op == "route":
                result = route(result, self.y, k, self.width)
            elif op in ARITHMETIC:
                result = ARITHMETIC[op](result, k)
            elif op in COMPARE:
                if COMPARE[op](result, self.y):
                    result ^= k
                else:
                    result = (~result) ^ self.y
            else:
                result = OPS[op](result, k)
            result &= mask
        return result

    def source(self, fault=False):
        ty = f"u{self.width}"
        lines = [f"fn transform(v0: {ty}, y: {ty}) -> {ty} {{"]
        if any(op == "route" for op, _ in self.steps):
            lines.insert(0, route_source(self.width))
        for j, (op, k) in enumerate(self.steps):
            if op == "route":
                expr = f"route(v{j}, y, {k}{ty})"
            elif op in COMPARE:
                expr = f"if v{j} {op} y {{ v{j} ^ {k}{ty} }} else {{ (!v{j}) ^ y }}"
            else:
                if fault and op == ">>" and k == 17:
                    k = 16
                rhs = str(k) if op in ("<<", ">>") else f"{k}{ty}"
                expr = f"v{j} {op} {rhs}"
            lines.append(f"    let v{j+1} = {expr};")
        result = self.reference()
        # Check the entire word, including the top bit. Never truncate to an exit code.
        body = f"v{len(self.steps)}"
        decoy = result ^ (1 << ((self.index // 2) % self.width))
        lines.extend([f"    {body}", "}", "fn main() -> u8 {",
                      f"    let got = transform({self.x}{ty}, {self.y}{ty});",
                      f"    if got == {decoy}{ty} {{ 202 }} else {{",
                      f"        if got == {result}{ty} {{ {self.expected_exit} }} else {{ 201 }}",
                      "    }", "}"])
        return "\n".join(lines) + "\n"


def corpus(count=ORIGINAL):
    """The first 256 sources and their indices are frozen for previous reports."""
    if count < 0:
        raise ValueError("negative corpus size")
    yield from _expressions(min(count, ORIGINAL))
    rng = random.Random(SEED + 1)
    for i in range(ORIGINAL, count):
        width = (32, 64)[i % 2]
        high = 1 << (width - 1)
        edges = (0, 1, high - 1, high, high + 1, 2 * high - 1)

        def word():
            return rng.choice(edges) if rng.randrange(3) == 0 else rng.getrandbits(width)

        def divisor():
            return rng.choice((1, 2, 3, 7, 256, high, high + 1, 2 * high - 1, word() or 1))

        x, y = word(), word()
        # Pin both widths to the zero-trip, early-return and full-length paths.
        pair = (i - ORIGINAL) // 2
        if pair < 3:
            x, y = ((high, high + 1), (high, high), (high + 1, high))[pair]
        bits = (0, 3, high)[pair] if pair < 3 else word()
        steps = [("route", bits)]
        for _ in range(rng.randrange(2, 8)):
            op = rng.choice([*OPS, *COMPARE, *ARITHMETIC, "route"])
            if op in ("<<", ">>"):
                k = rng.randrange(width)
            elif op in ARITHMETIC:
                k = divisor()
            else:
                k = word()
            steps.append((op, k))
        # Leave each new operation observable as the final result in both widths.
        op = ("/", "%", "route", ">", "<=")[pair % 5]
        steps.append((op, divisor() if op in ARITHMETIC else word()))
        yield Case(i, width, x, y, tuple(steps))


def _expressions(count):
    rng = random.Random(SEED)
    for i in range(count):
        width = (32, 64)[i % 2]
        high = 1 << (width - 1)
        edges = (0, 1, high - 1, high, high + 1, 2 * high - 2, 2 * high - 1)
        def value():
            return rng.choice(edges) if rng.randrange(3) == 0 else rng.getrandbits(width)
        x, y = value(), value()
        if i < 98:
            x, y = edges[(i // 2) // 7], edges[(i // 2) % 7]
        steps = [(tuple(COND)[(i // 2) % 4], value())]
        for _ in range(rng.randrange(4, 12)):
            op = rng.choice([*OPS, *COND])
            k = rng.choice([0, 1, width-1, rng.randrange(width)]) if op in ('<<','>>') else value()
            steps.append((op, k))
        yield Case(i, width, x, y, tuple(steps))


def reduce_steps(case, reproduces):
    """Delete chunks, then individual steps until no single deletion preserves the mismatch."""
    if not reproduces(case):
        return None
    chunk = max(len(case.steps) // 2, 1)
    while chunk:
        for i in range(len(case.steps) - chunk + 1):
            trial = replace(case, steps=case.steps[:i] + case.steps[i + chunk:])
            if reproduces(trial):
                case = trial
                break
        else:
            chunk //= 2
    # An intermittent mismatch is still a failing run. Never label it reduced
    # unless an independent replay reproduces the final candidate.
    return case if reproduces(case) else None


def _write_case(source, case, fault):
    # Module edits must leave the root file untouched, even its timestamp.
    if hasattr(case, "write_sources"):
        case.write_sources(source, fault)
    else:
        source.write_text(case.source(fault))


def _expect_ok(stream):
    """A partial incremental reply must time out, just like a missing one."""
    for expected in b"ok\n":
        if not select.select([stream], [], [], 35)[0]:
            raise TimeoutError("incomplete incremental reply")
        if stream.read(1) != bytes([expected]):
            return False
    return True


def execute(binary, env):
    data = binary.read_bytes()
    if len(data) < 16 or struct.unpack_from("<II4xI", data) != (0xFEEDFACF, 0x0100000C, 2):
        raise ValueError("unexpected executable format")
    r = subprocess.run([binary], cwd=binary.parent, env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=8)
    if r.stdout or r.stderr or r.returncode < 0:
        raise RuntimeError(f"native run exited {r.returncode}, output {r.stdout[:130]!r} {r.stderr[:130]!r}")
    return r.returncode, sha256(data).hexdigest()


def session(kit, root, env, mode, cases, fault=False, *, rust_dialect=False):
    """Fresh binaries for the cold modes. One live compiler process for each incremental sequence."""
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        folder = Path(tmp)
        source, binary = folder / ("input.rs" if rust_dialect else "input.rt"), folder / "result"
        args = [kit / "rattle", "build", "--target", "arm64-macos", "--unproved",
                "--threads", "2", "--crate-name", "trial", "--output", binary,
                *MODES[mode], f"trial={source}"]
        got = []
        if mode != "incremental":
            for case in cases:
                _write_case(source, case, fault)
                binary.unlink(missing_ok=True)
                r = subprocess.run(args, cwd=folder, env=env, capture_output=True, timeout=35)
                if r.returncode or r.stdout or b"checks no proof" not in r.stderr:
                    raise RuntimeError(f"{mode} case {case.index}: {r.stderr[-700:]!r}")
                got.append(execute(binary, env))
            return got
        _write_case(source, cases[0], fault)
        with tempfile.TemporaryFile() as errors, subprocess.Popen(
                args, cwd=folder, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=errors, bufsize=0) as proc:
            try:
                for j, case in enumerate(cases):
                    if j:
                        _write_case(source, case, fault)
                        binary.unlink()
                        proc.stdin.write(b"\n")
                    if not _expect_ok(proc.stdout):
                        errors.seek(0)
                        raise RuntimeError(f"incremental case {case.index}: {errors.read()[-700:]!r}")
                    got.append(execute(binary, env))
                more, _ = proc.communicate(timeout=30)
                errors.seek(0)
                err = errors.read()
                if more or proc.returncode or b"checks no proof" not in err:
                    raise RuntimeError(f"incremental shutdown: {err[-700:]!r}")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        return got


def _check_jobs(jobs):
    if type(jobs) is not int or not 1 <= jobs <= 6:
        raise ValueError("use 1 to 6 compiler sessions")


def _batches(cases, jobs, compile_batch):
    """Schedule independent sessions in bounded windows, keeping edit and report order."""
    _check_jobs(jobs)
    groups = [cases[i:i+BATCH] for i in range(0, len(cases), BATCH)]
    if jobs == 1:
        for group in groups:
            yield group, compile_batch(group)
        return
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for start in range(0, len(groups), jobs):
            window = groups[start:start+jobs]
            yield from zip(window, pool.map(compile_batch, window), strict=True)


def run(kit, root, out, *, count=ORIGINAL, jobs=1):
    if count not in (ORIGINAL, EXPANDED):
        raise ValueError("unknown differential profile")
    _check_jobs(jobs)
    env = clean_environment(root)
    cases = list(corpus(count))
    results = []
    controls = {}
    for mode in MODES:
        def try_case(case, history=(), fault=False):
            batch = session(kit, root, env, mode, [*history, case], fault)
            for previous, (code, _) in zip(history, batch[:-1], strict=True):
                if code != previous.expected_exit:
                    raise ValueError(f"{mode} unstable replay before case {case.index}")
            return batch[-1][0]
        def minimize(case, history, wrong, fault):
            def reproduces(smaller):
                return try_case(smaller, history, fault) == wrong
            return reduce_steps(case, reproduces)
        # The injected case returns a known wrong result. The oracle still expects the original.
        probe = cases[9]
        wrong = try_case(probe, fault=True)
        if wrong != 201:
            raise ValueError(f"{mode} fault did not produce the expected disagreement")
        reduced = minimize(probe, (), wrong, True)
        if (reduced is None or len(reduced.steps) >= len(probe.steps) or
                (">>", 17) not in reduced.steps or try_case(reduced) != probe.expected_exit):
            raise ValueError(f"{mode} reducer control failed")
        (out / f"control-{mode}.rt").write_text(reduced.source(True))
        (out / f"correct-{mode}.rt").write_text(reduced.source())
        controls[mode] = dict(index=probe.index, before=len(probe.steps), after=len(reduced.steps),
                              expected=probe.expected_exit, observed=wrong)
        def compile_batch(group):
            try:
                return session(kit, root, env, mode, group)
            except Exception:
                for case in group:
                    (out / f"{mode}-{case.index}.rt").write_text(case.source())
                raise
        for group, batch in _batches(cases, jobs, compile_batch):
            for j, (case, (code, digest)) in enumerate(zip(group, batch, strict=True)):
                if code != case.expected_exit:
                    history = group[:j] if mode == "incremental" else []
                    for previous in history:
                        (out / f"before-{previous.index}.rt").write_text(previous.source())
                    (out / "original.rt").write_text(case.source())
                    shrunk = minimize(case, history, code, False)
                    if shrunk is not None:
                        (out / "reduced.rt").write_text(shrunk.source())
                    raise ValueError(f"{mode} case {case.index}: got {code}, expected {case.expected_exit}")
                results.append(dict(case=case.index, mode=mode, expected_word=str(case.reference()),
                                    status=code, expected_status=case.expected_exit,
                                    source_sha256=sha256(case.source().encode()).hexdigest(), binary_sha256=digest))
        print(f"PASS {mode}: {len(cases)} cases, control reduced to {len(reduced.steps)} operations", flush=True)
    if len({x["source_sha256"] for x in results}) != len(cases):
        raise ValueError("duplicate source")
    (out / "differential.json").write_text(json.dumps(results, indent=1) + "\n")
    return dict(seed=SEED, distinct_programs=len(cases), native_runs=len(results), modes=list(MODES),
                incremental_sessions=len(cases)//BATCH, edits_per_session=BATCH-1, disagreements=0,
                injected_controls=controls, results_sha256=sha256((out / "differential.json").read_bytes()).hexdigest())
