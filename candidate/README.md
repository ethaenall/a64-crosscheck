# Check a Rattle compiler on Apple silicon

The reference build uses [Foundation f71c807](https://github.com/rattle-foundation/rattle/commit/f71c807d4662ab55a117e197054af061da45f140). The [manifest](manifests/foundation-f71c807.json) identifies the compiler, dynamic library, local package, example, proof inputs and model. You can replay the checked-in words after the original CI artifacts expire.

For a complete Mac download, [verify the archive that Foundation CI built](../docs/hosted-archive.md). That manifest pins its compiler and theorem separately. A [later Mac build](../docs/mac-image-review.md) changed eleven signed images while preserving their instruction bytes. See how to reproduce the comparison and verify each archive.

## Replay the proofs

Run from the repository root with Python 3.11 or newer and Lean 4.33.1 (including Lake and leanchecker) on your path. Use a trusted Foundation checkout at the revision above. The GitHub workflow uses the same model sources.

```sh
git clone --filter=blob:none https://github.com/rattle-foundation/rattle.git ../crosscheck-foundation
FOUNDATION="$(cd ../crosscheck-foundation && pwd)"
git -C "$FOUNDATION" switch --detach f71c807d4662ab55a117e197054af061da45f140
python3 -IBu candidate/replay.py "$FOUNDATION"
python3 -IB candidate/matrix.py candidate/evidence
```

Replay checks 28 theorem dependencies, replays imports and rejects three incorrect claims. It reads pinned words. It cannot check a new compiler without fresh output. The small [schema 1 report](evidence/report.json) is the earlier 256-program recording with 26 theorem checks and one callee.

## Rebuild with the two CI files

Use an Apple silicon Mac with macOS 15 or newer, native Python 3.11+, Xcode Command Line Tools, Git and the Lean tools above. Allow a few GB in the temporary directory. The verifier executes the trusted compiler, its library, repository scripts and native outputs. Use an isolated account for testing.

The two inputs were `rattle` from `stage-a` and `libantt_facade.dylib` from `libantt_facade` in [Foundation run 51795191910](https://github.com/rattle-foundation/rattle/actions/runs/51795191910). The download commands require an authenticated GitHub CLI. GitHub expires these artifacts. If you already saved the files, the same command works offline with a complete local checkout. Never substitute a different build with the same version string.

```sh
mkdir ci-inputs
gh run download 51795191910 -R rattle-foundation/rattle -n stage-a -D ci-inputs/stage
gh run download 51795191910 -R rattle-foundation/rattle -n libantt_facade -D ci-inputs/facade
python3 -IBu candidate/verify_pair.py ci-inputs/stage/rattle ci-inputs/facade/libantt_facade.dylib \
    --repo "$FOUNDATION" --out pair-results --programs 256
```

This checks both hashes before execution, stages just those files and exports the pinned Git objects. The resulting report is ineligible for an archive compatibility claim. For the full profile omit `--programs 256`.

## Run an archive

The first manifest pins a **locally assembled test archive** using those same CI binaries, packaging inputs from [#610](https://github.com/rattle-foundation/rattle/pull/610) and the CLI hint fix in [#608](https://github.com/rattle-foundation/rattle/pull/608). This project distributes neither the archive nor the compiler. If you have that exact package, set `ARCHIVE` to its absolute path and use a new output directory.

```sh
python3 -IBu candidate/verify_candidate.py "$ARCHIVE" --repo "$FOUNDATION" --out run-1
python3 -IB candidate/matrix.py run-1
python3 -IB candidate/test_differential.py --controls "$ARCHIVE"
```

Select `--mode proof` or `--mode differential` to isolate a failure. Partial runs do not qualify for the matrix. A failed run returns nonzero. Keep logs, failure examples and paths private until you have reviewed them. See [how to inspect another release](../docs/releases.md).

## What is proved

| Function | Claim and limits |
| --- | --- |
| [distance](compiler/Compiled/Linked.lean) | For all pairs of 64-bit unsigned arguments in the modeled call state, the 26 words return the absolute difference. The [general callee proof](compiler/Compiled/Distance.lean) states the frame and memory assumptions. The source also has a separate AnTT proof. |
| [xor_words and and_words](compiler/Compiled/Bitwise.lean) | For every pair of 64-bit arguments, each 13-word image executes 12 instructions in a fixed entry frame and returns the expected word, PC, SP, FP and LR. The stack-overflow path is outside these two claims. |

The [distance notes](compiler/README.md) explain the signed stack guard. The nine complete distance binaries exercise concrete callers. A separate byte-checked copy of distance gets 103,175 full-width native comparisons. The two bitwise fixtures use unproved MIR links. Their whole-program checks expect exit 42 and exit 1 respectively. They have no source-level proof. None of this establishes general compiler correctness.

## Generated programs

A fixed seed generates 2,048 distinct sources. The first 256 preserve the original profile. The larger set adds unsigned division and remainder, comparisons, rotates, nested branches, early returns and bounded loops. Each of three modes uses the same Rattle ARM64 backend. The optimized build requests `-O3 --whole-program --no-fallback`. The incremental run uses 128 compiler processes, each with an initial input and 15 edits.

The programs use `--unproved`. [The reference tests](test_differential.py) compare Python against an independent C implementation. Each program checks its entire word against the reference and a decoy. The runner observes the exit code. It does not capture the full register value for these cases.

Each mode must reproduce a deliberately bad shift and reduce the example from nine operations to two. For a real disagreement, [the reducer](differential.py) replays prior incremental edits and tries deleting operations while preserving the observed failure. It writes the original and any reproducible reduction. A local minimum can still have a shorter equivalent program. Timeouts and compile failures save the batch for diagnosis.
