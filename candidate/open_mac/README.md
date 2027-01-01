# Open Rattle on Apple silicon

The [recorded program](fixture/distance_demo.rt) computes the unsigned distance between two 64-bit numbers. Can the instructions emitted for it survive a call, return the right value for inputs on both sides of 2⁶³ and restore the caller's registers?

Two checks are public. Lean replays the recorded instructions with the Open Rattle ARM64 model. An Apple silicon Mac can also run the same 26 instructions and compare the full return value against Python. Neither requires the compiler that generated the code.

## Run the public checks

Run from the root of A64 Crosscheck with Python 3.11 or newer.

**On Apple silicon** with Xcode Command Line Tools, run the hardware check.

```sh
python3 -IB candidate/open_mac/replay.py --native
```

Expect 103,175 comparisons of the 64-bit result, X19–X29 and SP. The runner [reads the words](Compiled/Extracted.lean) and checks each against an independent list before assembly. It verifies the linked instructions and the call destination before running. The overflow path leads to a trap in this test.

**On Linux or macOS** with Lean 4.33.1 and Lake, fetch the [pinned public model](https://github.com/openrattleorg/rattle/tree/c11db8233d3bb47e2db8c1dd878aa3f0e3d9b0f4/arm64-model) into a fresh directory. Only the model is needed.

```sh
model=$(mktemp -d)
git -C "$model" init -q
git -C "$model" sparse-checkout init --cone
git -C "$model" sparse-checkout set arm64-model
git -C "$model" fetch --depth=1 --filter=blob:none https://github.com/openrattleorg/rattle.git c11db8233d3bb47e2db8c1dd878aa3f0e3d9b0f4
git -C "$model" checkout -q --detach FETCH_HEAD
python3 -IBu candidate/open_mac/replay.py "$model"
```

The runner verifies the model fingerprint, replays six modules, audits 19 theorem dependencies and runs a fresh kernel check. Lean must reject three deliberate changes to an instruction, a return value and a step count. Add `--native` to the last line on Apple silicon to run both checks.

These public checks start at the recorded words. They cannot establish which binary produced them. Recompiling the programs and checking the Mach-O files requires a matching archive and its sources.

## Local archive experiments

The four manifests below record local builds. Those exact archives and source snapshots are unavailable publicly. Use the commands above to replay the public evidence. The commands below are for developers with the matching inputs.

| Profile | Local input |
|---|---|
| [preview](preview.json) | `396100ae2`, based on [the program suite in #1290](https://github.com/openrattleorg/rattle/pull/1290) |
| [integrated](integrated.json) | `269ac698f` adds Darwin executable lookup and optimizer tests |
| [current](current.json) | `111da8484` combines the port with `c11db8233` and corrects ARM64 target settings |
| [paths](paths.json) | `23f623c65` changes how the support library is built for repeatable packaging |

The Mac host work comes from [#998](https://github.com/openrattleorg/rattle/pull/998) and its contributors. The model belongs to Open Rattle. A64 Crosscheck supplies the checks, hardware comparisons and replay. See [NOTICE](../../NOTICE) for credits.


The compiler emits the distance function at `0x10000c77c` in the first executable. The overflow branch points 1,280 bytes back from the function entry. These addresses differ from those in the [Foundation experiment](../compiler/README.md). The [manifest](preview.json) binds the exact compiler, facade, archive, logic libraries, proof, model and bitwise executables. A different build requires reviewing those inputs again.

### With the matching private inputs

For the checkout-path experiment at `23f623c65`, run the following command from the root of A64 Crosscheck. Set the three paths to the local archive, the corresponding Git checkout and a new directory for the results.

```sh
python3 -B candidate/open_mac/run_open.py "$ARCHIVE" --repo "$OPEN" --out "$OUTPUT" --profile paths --jobs 4
```

On one Apple M5 Pro, two clean checkouts with different path lengths produced the same signed library. One path contained spaces and a non-ASCII character. The two checkouts used the same seed, AnTT executable, Cargo cache, Xcode and Rust toolchain. Three packages from the two builds matched byte for byte. That observation only establishes repeatability on this setup. The verifier checks the supplied archive against the recorded digest. Independent builds require a separate byte comparison.

### Earlier local builds

Use a trusted local copy of this repository, a checkout containing the exact preview commit, the matching tarball, native Python 3.11+, Xcode Command Line Tools and Lean 4.33.1 on Apple silicon. Run from the A64 Crosscheck root with a new output directory.

```sh
python3 -B candidate/open_mac/run_open.py "$ARCHIVE" --repo "$OPEN" --out "$OUTPUT"
```

For [the integrated build](integrated.json), add `--profile integrated`. The runner pins the new archive, compiler, library, theorem, bitwise images and all nine executable digests. The instruction words and linked addresses have to match the original Lean file exactly. Only the SHA-256 comments may differ. To test a future release, review its own artifacts and proof inputs first. An unrecognized archive fails before compilation.

For the newer test export, use `--profile current`. This selects a second reviewed ARM64 model. The old profiles still require their original model. The full run also checks which source branch the compiler selects for a Mac.

```sh
python3 -B candidate/open_mac/run_open.py "$ARCHIVE" --repo "$OPEN" --out "$OUTPUT" --profile current --jobs 4
```

To isolate that regression, add `--mode target`. The [test program](fixture/target.rs) returns 71 on Apple silicon, 19 on x86-64 Linux and 31 on ARM64 Linux. Each mode compiles it, edits the Mac return value to 73 and restores 71. Incremental mode uses the same compiler process across both edits. The runner checks each native exit status and the target settings the CLI prints. The old integrated archive reproduces the bug with `--profile integrated --mode target` and returns 19 on the first build. A target check tests observable behavior and does not prove the source expander correct.

Use `--jobs 5` to run up to five independent compiler sessions at once. The default is one. Edits within an incremental session stay serial and the report keeps the same case order.

Use `--mode proof` or `--mode differential` to run just one part. Each writes `report.json`. The differential check saves a row per run and the reduced controls. All extraction and compilation take place in temporary directories. Trust the source checkout and proof code you run. Hashes verify identity and signatures here are ad hoc.

## What passes mean

- [AnTT](fixture/proofs.antt) checks the distance program's intermediate representation for nine callers, including a caller that expects the wrong answer and must exit through the other path. Four altered source programs must fail before emission.
- [Lean](Compiled/Extracted.lean) binds the actual words to the linked addresses. It replays nine calls, recording the link, return value, stack pointer, frame pointer and saved registers. A separate guard check tests equality at the second stack guard. The test stops at the handler on a failed guard.
- [The arithmetic theorem](Compiled/Distance.lean) starts at the comparison, with the two input registers copied to X19 and X20. It covers every pair of unsigned 64-bit values through the write to X0, before the frame restore. The proof of the full call is limited to the replayed examples. [XOR and AND](Compiled/Bitwise.lean) cover arbitrary operands with the specified frame.
- [The native harness](hardware/native.py) checks 103,175 pairs on the 26 extracted words, with a trap placed where the overflow branch would land. It compares 64-bit results, SP and X19–X29. The signed executables run separately.
- The differential test compares exit statuses from 2,048 deterministic programs in three modes. Inputs, expected values and hashes make disagreements reproducible. The process exit status exposes only eight bits.

The verifier also checks 1,600 individual bit changes in memory. They test the comparator. The altered instructions never execute. Lean independently rejects a wrong instruction, result and step count. The tests and proofs leave the rest of the compiler, operating system and hardware outside their guarantees.

This port reuses A64 Crosscheck's Foundation fixtures and harness. The Open Rattle ARM64 model stays in its source repository under the original contributors' licenses.
