# Did the indirect call reach its callee?

An ARM64 call through X30 has to read the target from X30 before it writes the return address there. Get the order wrong and execution can resume at the right instruction while the callee never runs.

This experiment uses the two nine-word functions from [Foundation #1553](https://github.com/rattle-foundation/rattle/pull/1553) and a control suggested by [Saad Fikri](https://github.com/rattle-foundation/rattle/pull/1553#pullrequestreview-6582546967). Change one word in the X30 function from `BLR X30` to `BL .+4`. Both instructions set the link. Only the first reaches the callee, which adds that link to X0.

## Run it

From the Crosscheck checkout, use Python 3.11 or later. The first command works without Lean or ARM64. The second needs a little-endian ARM64 Mac or Linux host and a native C compiler.

```sh
python3 -IB -m unittest discover -s conformance/blr
python3 -IB conformance/blr/run.py --count 4096
```

To check the proofs, put Lean 4.33.1 and its bundled Lake on PATH. Use a separate Foundation checkout. The older revision used by the mixed-function suite predates this instruction.

```sh
git clone --filter=blob:none --sparse https://github.com/rattle-foundation/rattle.git models/indirect
git -C models/indirect sparse-checkout set arm64-model
git -C models/indirect checkout --detach 9ed53745c33f923045e061685c80ff6c36f0f151
python3 -IB conformance/blr/verify.py models/indirect --native 4096
```

Omit `--native 4096` to replay the proofs against the expected words on another architecture. That report contains `"native": null`. The native command reads all 27 linked words, checks the observations, then gives Lean those words. A mismatch, incomplete capture, unexpected proof dependency or failed negative control exits with an error.

## What to expect

Let `P` be the entry address of each image and `x`, `y` its two inputs. ADD wraps at 64 bits. The call is at `P + 12`, the return site at `P + 16` and the callee at `P + 28`.

| Image | Instruction | Executed steps | Returned X0 | Final X16 |
| --- | --- | ---: | --- | --- |
| blr16 | BLR X16 | 9 | x + (P + 16) + y | P + 28 |
| blr30 | BLR X30 | 9 | x + (P + 16) + y | unchanged |
| skip | BL .+4 | 7 | x + y | unchanged |

For example, at `P = 0x1000` with inputs 3 and 7, the real call returns `0x101a` and the control returns 10. On a live system the addresses vary. The report leaves them out.

The [observer](probe.S) runs three adjacent images at different addresses. It records X0, X1, X16, NZCV, SP and FP, predicts the outer return site with ADR and records X30 on return. [Python](run.py) checks every field, including the expected result at each actual address. The X30 and skip records must differ only in X0. No raw register trace leaves the local check.

The first input is `3 7 9` (X0, X1, NZCV). Next come all 576 combinations of six edge values per operand and 16 flag states, followed by seeded pairs. Use `--native 65536` for the full schedule. Its SHA-256 over decimal `X0 X1 NZCV` rows with LF endings is `d3a7add9a90025f217c56ba08de5870075825b8cdccde9c938bbac9c8bc88179`. A full run executes 196,608 calls across the three images.

## Proof boundary

[Indirect.lean](Indirect.lean) uses the [Foundation model](https://github.com/rattle-foundation/rattle/tree/9ed53745c33f923045e061685c80ff6c36f0f151/arm64-model). Given the loaded words, a 16-byte aligned stack pointer and at least 16 bytes below it, the proofs cover fetch, decode, execution and return for every input. They specify X0 and X16, the saved frame and return PC. The other registers, SP, flags, vector registers, code and memory outside the frame are preserved.

`distinguishes_skip` compares two code maps at the **same** entry address. When the 36-byte image fits without wrapping, the final X0 values differ and all other registers, flags, PC, SP and data memory agree. This covers every input in the model at a shared base address. The hardware check samples inputs at separate addresses. The model uses separate code and data maps. It does not model virtual memory permissions or establish correctness of the native observer, the compiler, Darwin imports or arbitrary indirect calls.

[Boundary.lean](Boundary.lean) checks a concrete instance and a counterexample. Put the entry at 2⁶⁴ − 16 in the model and the link wraps to zero. The callee now adds zero. Both calls return 10 for inputs 3 and 7, and their final register and data states agree. This example explains the address assumption. We never try to map that address on a host.

[The verifier](verify.py) hashes the eight imported model sources, copies only those files into a fresh project and builds the proofs. It checks the linked images and result contracts, limits the dependencies of all six theorems to `propext` and `Quot.sound`, and runs `leanchecker --fresh` on the audit module and its imports. It then substitutes the skip instruction under the X30 name. Lean must reject that equality at the expected line. An unrelated build failure cannot satisfy the control.

The [portable tests](test_run.py) flip each of the 3,680 bits in a one-input capture individually. They also put the skipped result under the correct X30 header. This checks that the reader would catch a bad result even if the executable's bytes were right.
