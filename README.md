# A64 Crosscheck

Run a small AArch64 function on a processor, then give its linked instructions and inputs to both Rattle Lean models. A separate Python calculation checks the result and tells you how many instructions each model should execute.

A wrong return address can skip an addition and still give the right answer when the operand is zero. The instruction count catches that mistake. Run [the controls](tools/controls.py) to see this and five other failures.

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

## Capture a run

Live capture needs little-endian ARM64 and a native C compiler. Tested on Apple Silicon with Xcode Command Line Tools. The Linux ARM64 path has not been exercised here.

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

## Check the Lean proofs

From the source tree, with the two model paths set as above, run

```sh
python3 proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --controls
```

The [proof guide](proofs/README.md) gives the exact theorem, the address assumptions and an overflow example where the sign bit alone picks the wrong branch.

## Check code emitted by Rattle on Apple silicon

The [compiler verification guide](compiler/README.md) follows a proved Rattle program into its signed Mach-O executable. A Lean theorem checks the linked distance function for all unsigned 64-bit input pairs. Nine concrete callers and a full-width native comparison exercise the result on hardware. [Local evidence](results/compiler.md)

## Check the ARM64 backend

The [backend guide](backend/README.md) covers the 119 instruction encoders, five fixed words and a smaller set of execution and linker proofs. It includes two proposed fixes for signed conversions in checked Rattle code. The [results](results/backend.md) distinguish the formal claims from assembler, interpreter and hardware tests.

## Development checks

```sh
python3 -m unittest discover -s tests
python3 tools/controls.py "$OPEN/arm64-model"
python3 tools/controls.py "$FOUNDATION/arm64-model"
```

Native tests need ARM64. The adapter tests require `A64CHECK_ADAPTER` to point to a compiled reader. With the optional integration applied, run

```sh
(cd "$OPEN/arm64-model" && lake build a64-crosscheck && python3 test/crosscheck.py)
A64CHECK_ADAPTER="$OPEN/arm64-model/.lake/build/bin/a64-crosscheck" \
  python3 -m unittest discover -s tests
```

Repeat with the Foundation checkout. Controls build a clean model and six deliberately changed copies in temporary directories. Each must produce the expected mismatch. Build errors do not count as detections. If model source changes prevent a precise substitution, update the control before relying on it.

[Local verification results](results/README.md) · [Attribution](NOTICE) · [Apache 2.0](LICENSE)

Developed with AI assistance from Codex. This is an independent project by Ethan (@ethaenall).
