# SPDX-License-Identifier: Apache-2.0
"""Rebuild the proved programs and extract their actual linked instruction words."""
from __future__ import annotations

from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys

from reader.macho import branch_target, checked_words, text_segment

HERE = Path(__file__).resolve().parent
PORT = "f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473"
BASE = 0x10000C000
HIGH = 1 << 63
# The fourth main deliberately tests the other path in the caller.
CASES = (
    ("base", 19, 61, 42), ("swapped", 61, 19, 42), ("equal", 19, 19, 0),
    ("mismatch", 19, 61, 43), ("zero", 0, 0, 0),
    ("signLt", HIGH - 1, HIGH, 1), ("signGt", HIGH, HIGH - 1, 1),
    ("wideLt", 0, HIGH, HIGH), ("wideGt", HIGH, 0, HIGH),
)
BAD = (
    ("untaken", "else { a - b }", "else { a - a }", "distance-ensures-as-written"),
    ("taken", "a < b { b - a }", "a < b { a - b }", "distance-overflow_sub-result"),
    ("contract", "(a - b) + (b - a)", "(b - a)", "distance-ensures-as-written"),
    ("caller", "result ≡ 42", "result ≡ 43", "main-ensures-as-written"),
)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def check_port(repo):
    build = repo / "build"
    compiler = build / "rattle"
    require((repo / "rattle/build/call-table/src/Lib.antt").is_file(),
            "run the Mac bootstrap first, missing call table")
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(rev == PORT, f"expected Mac port {PORT}, got {rev}")
    require(not subprocess.check_output(["git", "diff", "--no-ext-diff", "--name-only", "HEAD",
                                         "--", "rattle", "antt"], cwd=repo), "modified compiler sources")
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", compiler], check=True)
    fingerprint = digest(compiler)
    facade = digest(build / "libantt_facade.dylib")
    for i in (2, 3, 4):
        require(digest(build / f"stage{i}/rattle") == fingerprint, f"stage {i} compiler mismatch")
        require(digest(build / f"stage{i}/libantt_facade.dylib") == facade,
                f"stage {i} AnTT facade mismatch")
    print(f"PASS Mac port {rev}, stages 2/3/4 and compiler {fingerprint}", flush=True)
    print("AnTT facade", facade, flush=True)


def replace_once(text, old, new):
    require(text.count(old) == 1, f"expected one occurrence of {old}")
    return text.replace(old, new)


def build(repo, folder, cache, program, reject=None, *, crate="distance_demo", proof="proofs.antt"):
    folder.mkdir()
    source, binary = folder / f"{crate}.rt", folder / crate.replace("_", "-")
    source.write_text(program, encoding="utf-8")
    driver = repo / "rattle/bootstrap/macos/prove_macos.py"
    command = [sys.executable, "-B", driver, "--rattle", repo / "build/rattle",
               "--work", folder / "proof", "--logic-cache", cache, "-j", "4",
               "--target", "arm64-macos", "--crate-name", crate,
               "--proof", f"Lib.antt={HERE / 'fixture' / proof}", source, binary]
    fresh = not cache.exists()
    task = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=600)
    log = task.stdout
    if reject:
        require(task.returncode == 1 and not binary.exists() and reject in log and
                "the goal does not follow" in log and "rattle theorem failed with exit code 1" in log,
                f"missing expected rejection for {folder.name}\n{log[-1600:]}")
        return
    require(task.returncode == 0 and "theorem PROVED" in log and "VERDICT PASSED" in log,
            f"Rattle failed on {folder.name}\n{log[-1600:]}")
    if fresh:
        require("checked all 42 logic libraries" in log, "expected a fresh logic check")
    return binary, digest(folder / "proof" / f"{crate}.theorem")


@dataclass(frozen=True)
class Image:
    name: str
    a: int
    b: int
    status: int
    binary: Path
    sha: str
    main: tuple[int, ...]
    fn: tuple[int, ...]
    call: int
    target: int


def extract(binary, name, a, b, status):
    stamp = digest(binary)
    base, text = text_segment(binary)
    require(base == BASE and digest(binary) == stamp, "unexpected or unstable image")
    # Read the first function at its fixed start. The first RET must occur
    # before the startup code, and the function must contain exactly one BL.
    head = struct.unpack_from("<32I", text)
    caller = head[:head.index(0xD65F03C0) + 1]
    calls = [i for i, w in enumerate(caller) if w >> 26 == 0b100101]
    require(len(calls) == 1 and len(caller) in (24, 27), "unexpected main layout")
    call = calls[0]
    target = branch_target(base + call * 4, caller[call])
    require(target == base + 0x784 + 4 * (len(caller) - 24), "unexpected callee location")
    fn = struct.unpack_from("<26I", text, target - base)
    require(fn[-1] == 0xD65F03C0, "distance does not end with RET")
    return Image(name, a, b, status, binary, stamp, caller, fn, call, target)


def programs(repo, work):
    check_port(repo)
    fixture = (HERE / "fixture/distance_demo.rt").read_text(encoding="utf-8")
    cache = work / "logic"
    initial, first = build(repo, work / "base", cache, fixture)
    again, second = build(repo, work / "repeat", work / "logic-repeat", fixture)
    require(first == second and initial.read_bytes() == again.read_bytes(), "non-reproducible output")
    logic = digest(cache / "linux_logic.hashes")
    require(logic == digest(work / "logic-repeat/linux_logic.hashes"), "logic library drift")
    require(logic == "7687711a4d6877d1e9086934145c6e92cda9b10fcd5c7fcdbdb13c5b9ca1f985",
            "logic libraries differ from the reviewed Mac build")
    print("Logic hashes", logic, flush=True)
    print("PASS two clean builds with 42 logic libraries each, theorem", first, flush=True)
    print("Base Mach-O", digest(initial), flush=True)
    for name, old, new, diagnostic in BAD:
        build(repo, work / name, cache, replace_once(fixture, old, new), diagnostic)
    print(f"PASS {len(BAD)} incorrect source programs rejected before emission", flush=True)
    images = []
    for name, a, b, test in CASES:
        status = 42 if abs(a - b) == test else 1
        program = replace_once(fixture, "distance(19, 61) == 42", f"distance({a}, {b}) == {test}")
        program = replace_once(program, "result ≡ 42", f"result ≡ {status}")
        if name == "base":
            require(program == fixture, "base inputs changed")
            binary = initial
        else:
            binary, _ = build(repo, work / name, cache, program)
        image = extract(binary, name, a, b, status)
        require(not images or image.fn == images[0].fn, f"distance changed in {name}")
        images.append(image)
    require(digest(cache / "linux_logic.hashes") == logic, "logic libraries changed during build")
    print(f"PASS {len(images)} source proofs and signed binaries with identical 104-byte callee", flush=True)
    return images


def literal(words):
    chunks = [", ".join(f"0x{w:08x}" for w in words[i:i+4]) for i in range(0, len(words), 4)]
    return "#[\n    " + ",\n    ".join(chunks) + "]"


def observations(images):
    """Only reviewed case names and extracted integers enter the Lean source."""
    require([(i.name, i.a, i.b) for i in images] == [case[:3] for case in CASES],
            "missing or reordered test cases")
    first = images[0]
    header = f"""-- SPDX-License-Identifier: Apache-2.0
-- Extracted by build_cases.observations from the signed Rattle executables.
import Compiled.Observe

namespace Compiled
open A64

theorem linked_words :
    mainPC = {BASE:#x} ∧ fnPC = {first.target:#x} ∧
    mainWords = {literal(first.main)} ∧
    fnWords = {literal(first.fn)} := by
  decide +kernel
"""
    parts = [header]
    for image in images:
        require(image.fn == first.fn, "inconsistent callee")
        before = image.call
        inside = 22 if image.a < image.b else 21
        after = 11 if image.status == 42 else 10
        resume = BASE + 4 * (before + 1)
        caller = "mainWords" if image is first else literal(image.main)
        parts.append(f"""
-- {image.name} Mach-O SHA-256 {image.sha}
theorem run_{image.name} :
    observe {caller} {image.target:#x} {before} {inside} {after} =
    expected {image.target:#x} {image.a} {image.b} {resume:#x} {image.status} := by
  decide +kernel
""")
    return "".join(parts) + "\nend Compiled\n"


def mutation_checks(images, source):
    """Flip every bit of both functions in memory without executing a mutation."""
    image = images[0]
    base, text = text_segment(image.binary)
    count = 0
    for pc, words in ((base, image.main), (image.target, image.fn)):
        checked_words(base, text, pc, list(words))
        for bit in range(32 * len(words)):
            changed = bytearray(text)
            changed[pc - base + bit // 8] ^= 1 << (bit % 8)
            actual = struct.unpack_from(f"<{len(words)}I", changed, pc - base)
            if pc == base:
                variants = [replace(image, main=actual), *images[1:]]
            else:
                # Even if a compiler changed the body in every build identically,
                # the linked word equality with the reviewed proof must break.
                variants = [replace(item, fn=actual) for item in images]
            require(observations(variants) != source, "mutation left the proof input unchanged")
            try:
                checked_words(base, changed, pc, list(words))
            except ValueError as error:
                require("word mismatch" in str(error), str(error))
                count += 1
            else:
                raise ValueError(f"missed bit {bit} at {pc:#x}")
    require(count == 1600, "incomplete mutation sweep")
    print(f"PASS {count} single-bit changes rejected across main and distance", flush=True)


def run_images(images, expected=lambda a, b: abs(a - b)):
    for image in images:
        require(digest(image.binary) == image.sha, "executable changed after proof")
        result = subprocess.run([image.binary], capture_output=True, timeout=15)
        require(result.returncode == image.status and not result.stdout and not result.stderr,
                f"{image.name} exited {result.returncode}, expected {image.status} and no output")
        print(f"PASS {image.name} inputs ({image.a}, {image.b}), proved result {expected(image.a, image.b)}, "
              f"observed exit {result.returncode}, {image.sha}", flush=True)
