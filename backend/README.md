# From Rattle encoders to ARM64 instructions

This is the first part of a backend correctness proof. It covers the instruction words in the Mac port's `arm64.rt`, then follows a smaller set through decoding, execution and linking. The distinction matters. A correct encoding for `BL` still calls the wrong function if the linker computes the wrong displacement.

The [local results](../results/backend.md) separate source proofs, model proofs, native execution and integration tests. The suite keeps the compiler and both model checkouts untouched.

## A failure worth fixing first

The prologue instruction `stp x29, x30, [sp, #-16]!` saves the frame pointer and link register. Rattle uses a displacement in units of eight bytes. Its [minimal reproducer](oracle/repro.rt) asks for `stp_pre(29, 30, 31, -2)` and expects `0xa9bf7bfd`.

The original `mask_signed` casts `-2` to `u32` before applying the mask. Strict MIR raises `LossyCast`. The ordinary unproved build permits truncation. The observed failure concerns checked execution and proof obligations. This test found no wrong native prologue.

The [candidate patch](source/mask-signed.patch) masks the wide signed value first, then converts a number known to fit in `u32`. A literal maximum and a bounded shift and subtraction let the standalone Rattle checker prove the entire helper without core wrappers. We test the smaller cast-order edit too. The checked-in patch is the variant used for the source proof and self-host test.

A second instance occurs before branch encoding. The normal and incremental linkers both read a wrapping unsigned subtraction as a signed displacement. On the distance example's backward guard this can fault before the range check in strict MIR. The [second patch](source/link-cast.patch) uses `.cast_signed()` to reinterpret the bits. [The linker fixtures](linkcheck.py) exercise the two expressions in isolation. The Lean theorem specifies that reinterpretation mathematically. It assumes the lookup and word installation succeed.

## What is proved

| Layer | Result and boundary |
| --- | --- |
| Rattle MIR | [AnTT contracts](source/README.md) specify all 119 instruction functions and 11 helpers as arithmetic over their declared arguments. Five wrappers check fixed words. The standalone copy keeps 128 bodies unchanged. It repairs `mask_signed` and uses checked subtraction in `lsl_imm`. [Shift](Backend/Shift.lean) shows the original wrapping operations equal those bounded differences. [Signed](Backend/Signed.lean) proves the low-bit formula and that the narrowed value fits for every input and width. |
| Instruction words | [The translator](encoder.py) reads the pinned expression subset. [The layouts](layouts.py) specify fields independently, most significant first. Lean checks every bit of all 124 outputs for arbitrary operands, including masked fields. Width and condition codes, XZR and the intended signed mask have a reviewed interpretation. Invalid field values can still encode reserved instructions. |
| Decoding | [RoundTrip](Backend/RoundTrip.lean) proves 30 field-level results. [Bridge](Backend/Bridge.lean) connects 36 encoder forms and aliases to the shared decoder. Additional [pair and test-bit layouts](Backend/RoundTrip.lean) cover STP post-index, LDP pre-index and the split bit field in TBZ and TBNZ. |
| Local decoder | [Extra](Backend/Extra.lean) proves the original decoders miss 12 more forms, decodes those words after the existing MOVN rule and preserves earlier successful runs. [Negative](Backend/Negative.lean) checks reserved fields and nearby encodings. |
| Memory | [Bytes](Backend/Bytes.lean) proves little-endian store effects and reloads. [Memory](Backend/Memory.lean) connects scaled, unscaled and writeback encodings to loads and stores. [Pairs](Backend/Pairs.lean) covers signed offset, pre-index and post-index for doubleword pairs. |
| Additional instructions | [Access](Backend/Access.lean) preserves successful earlier runs. [Dispatch](Backend/Dispatch.lean) checks decoder priority for [conditional selects and 32-bit comparisons](Backend/Select.lean). [TestBranch](Backend/TestBranch.lean) proves bit tests and a conditional label wrap counterexample. |
| Products and bit operations | [Product](Backend/Product.lean), [Permute](Backend/Permute.lean), [Carry](Backend/Carry.lean) and [Logical](Backend/Logical.lean) cover the remaining integer encoders, shifted logic and extended arithmetic. [Page](Backend/Page.lean) checks the range of a local ADRP encoder. |
| Atomics and events | [Atomic](Backend/Atomic.lean) checks single-thread data effects at four widths. Execution stops on ambiguous STLXR register overlaps. The [atomic review](../results/arm64-atomic-review.md) covers both return values and memory effects. [System](Backend/System.lean) distinguishes hints, barriers, clearing a reservation and stopping at an exception. |
| Scalar FP and NEON | [FloatCode](Backend/FloatCode.lean) decodes the generated words. [Finite](Backend/Finite.lean) specifies finite arithmetic using scaled integers. [Vector](Backend/Vector.lean) covers register changes and the byte population-count reduction. |
| Integer execution | [Bitfields](Backend/Bitfields.lean) proves shifts and signed and unsigned extensions at all four widths. [Division](Backend/Division.lean) proves the two-instruction quotient and remainder sequence, including the machine results for zero divisors and signed overflow. |
| Indirect calls | [Indirect](Backend/Indirect.lean) covers ADR byte and label addresses, BR, BLR and the immediate leaf return. [CallFrame](Backend/CallFrame.lean) proves a seven-step wrapper restores the incoming link, registers, SP and flags and preserves memory outside its frame. The nested-call induction also covers any finite chain of loaded direct-call wrappers ending at a RET leaf. |
| Programs | [Arithmetic](Backend/Arithmetic.lean) proves that any finite loaded sequence of 21 integer operations runs like a register-and-flags evaluator, preserves code and memory, and advances PC by four bytes per instruction. The evaluator shares register primitives with the models. |
| Constants | [Constant](Backend/Constant.lean) models `CodeBuf.load_imm` with one to four instructions. MOVZ and MOVK use the original models. [MoveNot](Backend/MoveNot.lean) proves both decoders reject 64-bit MOVN, adds an explicit local execution rule and proves all old successful runs are preserved. With this extension, loading any 64-bit value into X0–X30 is correct, including all ones. [Wide](Backend/Wide.lean) additionally proves fixed-length sequences seeded with either MOVZ or MOVN. |
| Control flow | [Branches](Backend/Branches.lean) proves signed scaled targets, link and flag behavior. [Labels](Backend/Labels.lean) proves the effect of six kinds of branch patches after lookup. The proof requires distinct patch sites, a selected in-bounds site, indices below 2⁶³, valid conditions, a fitting displacement and a loaded, aligned, nonwrapping image. Other words are preserved. It does not promise that a target points to mapped code. |
| Linking | [Direct](Backend/Direct.lean) proves the B/BL signed displacement guard, scaling, relocated target and return address. [Offset](Backend/Offset.lean) proves the two-word unsigned offset and three-word X27-relative address sequences. The guard tests the wrapped 64-bit sum against 2³². Address loads require a destination distinct from X27 and XZR. Both arguments assume successful symbol resolution and that the correct words were installed. |
| Linked example | [Linked](Backend/Linked.lean) reconstructs 24 caller words and 26 callee words through the encoder definitions. For the state reached at this call, the compiled distance function returns the correct value for all 2¹²⁸ input pairs. The [earlier proof](../compiler/README.md) supplies the execution argument. The instruction choices are transcribed from this program. |

The source contracts and the Lean models are separate proofs. Neither proof verifies the translator. The source hashes, independent arithmetic formulas, assembler comparisons and negative controls make mismatches observable. The two models share decoder code and differ in how they represent memory.

## Reproduce locally

Use a trusted native Apple Silicon checkout of the Mac port at `f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473` with the compiler, facade, stages 2–4 and call table already built. Use Lean 4.33.1, Xcode command line tools and the model snapshots in the [input table](../results/compiler.md). The scripts run trusted local compiler and Lean sources. They never install or fetch dependencies.

From the suite root, run

```sh
python3 -B -m unittest discover -s backend/oracle
python3 -B -m unittest discover -s backend/source
python3 -B -m unittest discover -s backend
python3 -B backend/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
```

For an optional exhaustive check of STLXR operands with Apple clang 21, run `python3 -B backend/oracle/stlxr.py`. This compares all register combinations with the assembler and checks every rejected source line.

Each run builds in temporary directories. `check.py` verifies the pins, applies both patches to a copy, generates layout and assembler propositions, runs the AnTT and MIR checks, rebuilds the signed example and tests MOVN on the host. It also runs the [integer probe](oracle/integers.py) on Apple Silicon and feeds the linked body to [both extended models](Backend/Probe.lean). It checks theorem dependencies, replays the imports from an empty Lean kernel and requires 57 damaged encodings and ten false semantic statements per model to fail at the expected proof lines. See the [original checks](../results/arm64-proofs.md), [Wave 2](../results/arm64-proofs-w2.md) and [Wave 3](../results/arm64-proofs-w3.md) for coverage, results and limits. To retain the standalone Rattle theorem and logs, follow [the source guide](source/README.md).

For an additional integration test use Python 3.11 or newer and run

```sh
python3 -B backend/rebuild.py --compiler "$MAC_PORT"
```

This uses the existing compiler and AnTT facade to build the patched sources in a private directory, then builds them again with the result. It checks signatures, byte equality, changes from the seed, native regressions, live incremental edits, MIR cases, the example and the encoder theorem. The signed example must be identical across compilers. Each compiler has its own pinned theorem hashes because the checked modules record a kernel build ID. The port's own self-host builder and native regression tests use `--unproved`. Their success establishes reproducibility and compatibility. Formal results come from separate AnTT and Lean runs.

## Build the test adapters

The historical run reports use two standalone Lean readers. Set `OPEN` and `FOUNDATION` to the pinned checkout roots, each containing `arm64-model`. Run these commands from the suite root with Lean 4.33.1 on PATH. Use the same shell for the test commands in the reports.

```sh
set -eu
mkdir -p build
readers=$(mktemp -d "$PWD/build/readers.XXXXXXXX")
python3 -B - "$readers" "$OPEN" "$FOUNDATION" <<'PY'
from pathlib import Path
import sys
from a64check.models import build

for name, checkout in zip(("open", "foundation"), sys.argv[2:]):
    out = Path(sys.argv[1]) / name
    out.mkdir()
    print(build(Path(checkout) / "arm64-model", out))
PY
export OPEN_ADAPTER="$readers/open/model/reader"
export FOUNDATION_ADAPTER="$readers/foundation/model/reader"
for reader in "$OPEN_ADAPTER" "$FOUNDATION_ADAPTER"; do
  A64CHECK_ADAPTER="$reader" python3 -B -m unittest discover -s tests
done
```

This uses a fresh directory under `build/` every time. The historical measurements describe the implementations at the time of each run. Current tests also cover later changes.

## Toward the entire backend

The port contains 16 ARM64 source files. Its build still sets `proves_on_build = False`. There is no compiler-wide correctness theorem here.

1. Connect `buf.rt` directly to the Lean buffer model with a checked emission trace. Cover label lookup, failure paths, competing writes after the selected ADR patch and serialized bytes.
2. Prove instruction selection in `ops.rt` and `emit.rt` against MIR semantics. Start with integer expressions and branches, then include loads, calls, stack slots, spills and ABI preservation.
3. Extend execution coverage to register-offset addressing, floating point, atomics and SIMD. State fault, alignment and concurrency assumptions explicitly.
4. Compose fragment proofs with layout, symbol resolution and relocation. Check Mach-O, ELF and incremental output independently. Separate runtime and operating-system assumptions from compiler claims.
