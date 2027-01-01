# A64 Crosscheck

Run a small AArch64 function on a processor, then give its linked instructions and inputs to both Rattle Lean models. A separate Python calculation checks the result and tells you how many instructions each model should execute.

A wrong return address can skip an addition and still give the right answer when the operand is zero. The instruction count catches that mistake. Run [the controls](tools/controls.py) to see this and five other failures.

**Want to run a Rattle program on a Mac?** [Start with the Apple silicon example](examples/mac-first-run/). It runs on its own. You can skip the Python package below.

## Try the verifier in a minute

On Linux or macOS with Python 3.9 or newer, clone this repository or unpack a
[source release](https://github.com/ethaenall/a64-crosscheck/releases). The Python CLI has no runtime dependencies.
The proof projects and release tools live in the source tree.

```sh
git clone https://github.com/ethaenall/a64-crosscheck.git
cd a64-crosscheck
python3 -m venv .venv
.venv/bin/python -m pip install .
.venv/bin/a64check --version
.venv/bin/a64check replay
```

Expect 32 functions and 1,024 cases. Replay checks the included recording against Python. To run the same cases on an ARM64 processor, use `.venv/bin/a64check run --functions 32 --inputs 32`. Add `--json` to record the version, schedule and corpus digest.

## How Rattle uses these cases

An ARM64 call can reach the right address and still leave the wrong flags for a branch inside the callee. Both projects use the same 1,024 cases from [A64 Crosscheck 0.1.0](https://github.com/ethaenall/a64-crosscheck/releases/tag/v0.1.0).

[Inspect the call in function 16](conformance/bl/). Run `python3 -IB conformance/bl/run.py` on ARM64 macOS or Linux to check all 16 flag inputs at the call site, inside the callee and after return. The control callee clears Z after the entry measurement.

* [Rattle Foundation #654](https://github.com/rattle-foundation/rattle/pull/654) keeps a copy of the runner in its tree. [Mac](https://github.com/rattle-foundation/rattle/actions/runs/51957273691/job/160642340438) and [Linux](https://github.com/rattle-foundation/rattle/actions/runs/51957273691/job/160642340677) each compared native ARM64 results with Python and Lean across 19,644 model steps. When the Linux job made `BL` clear the zero flag in the model, the first input to function 16 produced NZCV 11 instead of 15.
* [Open Rattle #2040](https://github.com/openrattleorg/rattle/pull/2040) replays the recorded instructions and outcomes in Lean without needing ARM64 hardware. The [model test](https://github.com/openrattleorg/rattle/actions/runs/51955676420/job/160637405386) caught a deliberately incorrect carry rule.

## Check Open Rattle machine code

On an Apple silicon Mac with Xcode Command Line Tools and native Python 3.11+, run
the recorded 26-instruction distance function against 103,175 input pairs.

```sh
python3 -IB candidate/open_mac/replay.py --native
```

[Replay the Lean proofs on Linux or macOS](candidate/open_mac/README.md#run-the-public-checks)
using a public model and the recorded words. Both checks work without a compiler archive.

## About the Mac example

[Edit and run a native program](examples/mac-first-run/) with Apple’s Command Line Tools on macOS 15 or later. The [launcher](https://github.com/ethaenall/a64-crosscheck/blob/ab7f038fcf34ce10f3d059f6d9426a430b4f1ca5/examples/mac-first-run/try-mac.py) checks a specific experimental Foundation package before use. GitHub lists the new download for expiry on January 5, 2027. Saved archives from all three reviewed builds work offline. After `--download`, keep the generated `run` and its archive together. With this launcher, [create another project offline](examples/mac-first-run/#make-another-project-offline) with `./rattle-demo/run --new second-demo`. Keep the example in plain `.rt` files. Earlier builds sometimes picked the wrong platform module. To check the package before running the compiler, use [`--prepare-only`](examples/mac-first-run/#check-the-package-before-running-the-compiler). The example skips proofs and ships separately from 0.1.1.

## Try the recording

From this directory, with Python 3.9 or later, run

```sh
python3 -m a64check replay
```

This checks the included 1,024 cases against Python. It needs no compiler or external Python packages. To run the same cases through both Lean models, use trusted local copies of [Open Rattle](https://github.com/openrattleorg/rattle) and [Rattle Foundation](https://github.com/rattle-foundation/rattle) with Lake and their pinned Lean toolchains installed.

```sh
OPEN=/path/to/open-rattle
FOUNDATION=/path/to/foundation-rattle

python3 -m a64check replay --model "$OPEN" --model "$FOUNDATION"
```

A model path can also point directly to `arm64-model`. The driver copies Lean sources into a temporary build directory. It uses the project's `test/Crosscheck.lean` if present or the [bundled reader](a64check/Crosscheck.lean) otherwise. Neither checkout needs a patch. Identical A64 sources count as a duplicate even with different readers. Each reported source digest covers the model sources, toolchain pin and reader.

## Shrink a model mismatch

If replay reports a disagreement, run the reducer against the same trusted model and recording.

```sh
a64check reduce run.json --model "$OPEN" --json
```

Omit `run.json` for the bundled recording. By default the reducer picks the first mismatch. To investigate another one, add `--function 17 --input 1` using the numbers from replay. The command validates the whole recording, builds the Lean reader and checks the full reply. It runs the model with synthetic addresses. It never executes the recorded instructions on your CPU.

The JSON includes the original and reduced results, the model and corpus digests and a `reader_input` string you can feed to the same Lean reader. Exit 0 means it reproduced a disagreement. If the model agrees, the reply is incomplete or the mismatch fails to repeat alone, the command exits nonzero.

Try `python3 tools/controls.py "$OPEN/arm64-model"` on the [pinned model](https://github.com/openrattleorg/rattle/tree/84834120158b500e9003f7c1b0a5cff97b80c449/arm64-model). The last control makes a temporary copy of the model skip the first instruction after each call. With zero operands the result still matches. Function 17 shrinks from 32 calls to one, leaving seven instruction words. The model takes six steps where Python expects seven.

The reducer keeps the input and the first differing field. It stops when removing any one remaining [operation](a64check/spec.py) loses that mismatch. A call frame and a conditional pair each count as one operation. The values can change. Check the cause in the smaller program before filing a bug. Other deletion orders can give smaller examples.

## Check a compiler

| Question | Start here |
| --- | --- |
| Does the processor agree with the models? | [Native capture](#capture-a-run) and [recorded results](results/README.md) |
| Is the linked function correct for arbitrary inputs in the modeled state? | [Three functions from a Mac compiler](candidate/README.md) |
| Can I replay the machine-code proofs without that compiler? | [Replay with a pinned Foundation model](candidate/README.md#replay-the-proofs) |
| Did a new build change a generated program? | [Three build modes and automatic reduction](candidate/README.md#generated-programs) |
| Why did a signed executable change? | [Compare two Mac builds](docs/mac-image-review.md) |
| Does the Mac target actually select Mac code and library values? | [Target selection across edits](docs/releases.md#check-the-mac-target) |
| Will the archive install on a clean Mac? | [Install test, measurements and repeat runs](docs/releases.md) |
| Which parts of the backend are covered? | [Encoding and execution results](results/backend.md) |

The compiler checks cover specific instructions, functions and builds. The compiler, OS, and CPU remain outside any whole-system proof. This is an independent project by [Ethan](https://github.com/ethaenall). [Source credits](NOTICE) include the Rattle port and model authors.

## Capture a run

Live capture needs little-endian ARM64 and a native C compiler. The [original results](results/README.md) used an Apple M5 Pro with the Xcode Command Line Tools. The [CI workflow](.github/workflows/check.yml) requests both macOS and Linux ARM64 runners.

```sh
python3 -m a64check run --model "$OPEN" --model "$FOUNDATION" \
  --seed 23 --functions 512 --inputs 256 --record mixed.json --json

python3 -m a64check replay mixed.json --model "$OPEN" --model "$FOUNDATION"
```

The default run uses 64 functions with 64 cases each. The limits are 512 functions, 4,096 inputs per function and 131,072 cases per run. Use a new filename for each recording. The driver creates it only after all requested checks pass. A mismatch exits nonzero. For data mismatches the diagnostic includes the program, input, operands, initial flags and differing field.

* The native runner assembles a fixed vocabulary of integer operations, forward branches and stack frames. It checks linked words against a separate encoder. Files supplied to `replay` never run as native instructions.
* Live comparisons cover X0, X1, the NZCV condition flags, the stack pointer, frame pointer and link register. The observation site gives the return PC. Step counts come from Python and Lean, not hardware performance counters.
* A recording contains linked words, inputs and validated X0, X1 and NZCV outputs. Replay regenerates the schedule and checks every byte, including order and completeness. It uses synthetic addresses for model execution. The digest identifies the contents. Anyone can regenerate them without a processor.
* The mixed profile adds `ADDS`, `SUBS`, `ANDS`, `CMP`, `B.EQ`, `B.LT`, `B.CS` and `CBZ` to the original generator. The fixed cases include carry, signed overflow, equality, high bits and up to 32 nested calls. See the [templates](a64check/native.py) and [reference](a64check/spec.py).

## Reproduce Foundation's earlier test

The `calls` profile preserves the generator and input order from [Foundation PR #293](https://github.com/rattle-foundation/rattle/pull/293). To also check the observations with its own Lean executable, build that target in a trusted Foundation checkout.

```sh
(cd "$FOUNDATION/arm64-model" && lake build a64-functions)
python3 -m a64check run --profile calls --seed 23 --functions 512 --inputs 256 \
  --foundation-oracle "$FOUNDATION/arm64-model/.lake/build/bin/a64-functions" \
  --model "$OPEN" --model "$FOUNDATION"
```

The original theorem in [Calls.lean](https://github.com/rattle-foundation/rattle/blob/df97df8cbe59ac4da461d405873b26126ad74f35/arm64-model/test/A64Test/Calls.lean) applies to that smaller generator. The [mixed-function proof](proofs/README.md) extends the guarantee to all 15 templates, including both paths through every conditional branch and exact dynamic step counts. These results establish neither general ARM64 correctness nor correctness of either compiler. They do not cover arbitrary loads, faults, tagged addresses, intermediate memory states or runtime performance. The models share ancestry, so agreement between them alone is weak evidence.

## Check an indirect call

What if a call returns normally but skips its callee? The [BLR experiment](conformance/blr/README.md) compares two indirect calls with a one-instruction change that bypasses the callee. Lean checks all three functions against the words read from the native executable. For BLR X30, only the result in X0 gives away the skipped call among the registers we measure.

## Check the Lean proofs

From the source tree, with the two model paths set as above, run

```sh
python3 proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --controls
```

The [proof guide](proofs/README.md) gives the exact theorem, the address assumptions and an overflow example where the sign bit alone picks the wrong branch.

## Check code emitted by Rattle on Apple silicon

The [compiler verification guide](compiler/README.md) follows three proved Rattle programs into their signed Mach-O executables. Lean checks unsigned [distance](results/compiler.md), [minimum and maximum](results/arm64-proofs-w3.md) for every pair of 64-bit inputs. Eleven concrete callers and full-width native comparisons exercise the results on hardware.

The [Darwin errno check](conformance/errno/README.md) follows two copies of a lookup in a Foundation Mac compiler. Lean checks both branch paths for every 64-bit input. An Apple silicon probe checks the same 136 bytes at both alignments and catches three deliberately introduced faults.

The [16-bit Darwin lookup](conformance/wide/README.md) catches a deliberately altered branch even when it returns the right number. At error 107 both paths return −1131. The check follows the branch in Lean and observes the table address in X9 on Apple silicon. It covers two table revisions at eight sites in four pinned compiler images.

## Check the ARM64 backend

The [backend guide](backend/README.md) covers the 119 instruction encoders, five fixed words and a smaller set of execution and linker proofs. It includes two proposed fixes for signed conversions in checked Rattle code. The [results](results/backend.md) distinguish the formal claims from assembler, interpreter and hardware tests.

The [integer and indirect-call checks](results/arm64-proofs.md) follow 12 more encodings through a local decoder extension. The [memory, branch and ABI checks](results/arm64-proofs-w2.md) add byte-level stores, select and test-bit semantics, wide constants and nested calls. [Wave 3](results/arm64-proofs-w3.md) adds multiply, bit operations, scalar FP, NEON, single-thread atomics and system events. The [revised Apple Silicon probe](results/arm64-atomic-review.md) checks 377 results per input pair against both extended models, including the returned value and the memory update for each atomic exchange.

## Cite a result

Cite [A64 Crosscheck 0.1.1](https://doi.org/10.5281/zenodo.25657386) using [CITATION.cff](CITATION.cff). For work on a later commit, include its Git SHA. When you report a comparison, include the compiler digest, model revision, seed and CPU so someone else can repeat it. The [hosted archive example](docs/hosted-archive.md) shows how to identify the exact build.

## Development checks

```sh
python3 -m unittest discover -s tests
python3 tools/controls.py "$OPEN/arm64-model"
python3 tools/controls.py "$FOUNDATION/arm64-model"
```

For every Python test directory, run `bash tools/test.sh` with Python 3.11 or newer and a C compiler. Live tests need ARM64. Six reader tests use `A64CHECK_ADAPTER` if you set it to a built reader. The controls build each model in a fresh folder and deliberately change six copies. Only the expected mismatch counts. A compiler error does not.

[How the checks fit together](docs/architecture.md) · [Contributing](CONTRIBUTING.md) · [What CI runs](.github/workflows/check.yml)

[Local verification results](results/README.md) · [Attribution](NOTICE) · [Apache 2.0](LICENSE)
