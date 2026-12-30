# ARM64 arithmetic, atomics, scalar FP and two compiled comparisons

These counts describe the original probe before the atomic corrections. The [atomic review](arm64-atomic-review.md) adds measurements and stricter operand checks.

Local verification on Apple Silicon, 29 December 2026. [Wave 2](arm64-proofs-w2.md) had **642 public backend theorems in 33 modules per model**. This change adds 74 in 11 modules, bringing the count to **716 in 44 modules**. The compiled-program library is counted separately.

## What the compiler emitted

Both new fixtures are total Rattle programs with [source proofs](../compiler/fixture/choose.antt). The contracts use natural-number subtraction with a floor at zero. The [extraction check](../compiler/choices.py) verifies each signature, locates the unique BL in the 24-word main, resolves it at its linked address, reads through the first RET and regenerates [the exact Lean input](../compiler/Compiled/ChoiceWords.lean), including both executable digests.

| Source | Contract | Machine-code theorem | Actual call | X0 at return |
| --- | --- | --- | --- | ---: |
| [minimum.rt](../compiler/fixture/minimum.rt) | `a − (a − b)` | [linked_minimum](../compiler/Compiled/ChoiceLinked.lean) | `choose(19, 61)` | 19 |
| [maximum.rt](../compiler/fixture/maximum.rt) | `a + (b − a)` | [linked_maximum](../compiler/Compiled/ChoiceLinked.lean) | `choose(61, 19)` | 61 |

[choice_correct](../compiler/Compiled/Choice.lean) proves both 21-word callees for **all 2¹²⁸ pairs** of unsigned 64-bit arguments. The proof follows the stack check, unsigned compare, both branch paths including equality, join, reloads and final RET. Either path executes 18 instructions. With a loaded image, `X28 + 192 ≤ SP` in natural numbers and the model's SP/link bounds, the callee restores SP, returns to X30, preserves every general register except X0 and X9, leaves the flags of the argument comparison and preserves memory outside `[SP − 40, SP)`. [Stack.lean](../compiler/Compiled/Stack.lean) handles the one register-pair spill below the frame pointer.

The two linked proofs take the state after ten instructions of each actual main. BL at `0x10000c028` reaches `0x10000c784`, with link `0x10000c02c`. Varying only X0 and X1 discharges the entry conditions for every pair. For the original arguments, each full main runs 39 instructions and returns 42. The universal result covers the callee through its RET. It makes no assertion about arbitrary callers, loader startup or the runtime overflow handler.

## Encoder audit

I compared the pinned `rattle/compiler/backend/arm64/src/arm64.rt` against the [translator](../backend/encoder.py), [layout generator](../backend/layouts.py), generated modules and the Wave 2 [backend proofs](../backend/Backend/). All 119 encoder functions and five fixed words already had layout checks. The following **65 functions and four fixed words** lacked the additional family-level decoding and effect coverage. Helper functions are excluded.

| Group | Pinned names |
| --- | --- |
| Arithmetic and shifts | `add_imm12`, `sub_imm12`, `adc_reg`, `adcs_reg`, `sbc_reg`, `sbcs_reg`, `mvn_reg`, `lslv32`, `lsrv32`, `asrv32`, `rorv32` |
| Products and bit operations | `mul`, `umulh`, `smulh`, `clz`, `rbit`, `rev64`, `rev32`, `rev16` |
| System | `svc`, `udf`, `brk` and fixed `NOP`, `YIELD`, `DMB_ISH`, `CLREX` |
| Atomics | `ldar`, `stlr`, `ldaxr`, `stlxr`, `casal`, `swpal`, `ldaddal`, `ldclral`, `ldeoral`, `ldsetal`, `ldsmaxal`, `ldsminal`, `ldumaxal`, `lduminal` |
| Scalar FP | `fmov_from_gpr`, `fmov_to_gpr`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, `fmax`, `fminnm`, `fmaxnm`, `fsqrt`, `fabs`, `fneg`, `frintz`, `frintm`, `frintp`, `frinta`, `frintn`, `fmadd`, `fcmp`, `fcvt_s2d`, `fcvt_d2s`, `fcvtzs`, `fcvtzu`, `scvtf`, `ucvtf` |
| NEON | `cnt_8b`, `addv_8b`, `umov_b0` |

MSUB had prior coverage in the division sequence. AND, ORR and EOR had unshifted forms. The earlier SP arithmetic covered UXTX with zero shift. The wider instruction families below include local forms absent from this pin. The pin provides DMB ISH, CASAL and LDADDAL. It has no DSB, ISB or ADRP encoder.

## What the new proofs say

| Module | Added | Result |
| --- | ---: | --- |
| [Product](../backend/Backend/Product.lean) | 10 | MUL, MSUB, SMULH and UMULH, plus local MADD, SMULL and UMULL. The upper and lower halves reconstruct a signed or unsigned 128-bit product. |
| [Permute](../backend/Backend/Permute.lean) | 6 | RBIT, CLZ bounds including zero, byte lanes and reversal twice. Pinned `rev32` is REV W and `rev16` is REV16 W. The local REV32 X and REV16 X process eight bytes. |
| [Carry](../backend/Backend/Carry.lean) | 6 | Carry and borrow with optional NZCV updates, shifted immediate ADD/SUB and four W-register shifts. |
| [Logical](../backend/Backend/Logical.lean) | 6 | All four shifts and inversion after shifting for AND, ORR, EOR, BIC, ORN, EON, ANDS and BICS. Includes MVN and shared-model ADD/SUB/ADDS/SUBS with all eight extension options and shifts 0–4. |
| [Page](../backend/Backend/Page.lean) | 7 | Local ADRP, range rejection, target resolution, reconstruction of the byte address and the first two overflow collisions. |
| [Atomic](../backend/Backend/Atomic.lean) | 10 | Four widths. Reads return the old value, exchanges update the addressed field, CAS tests the truncated comparison, and a lost reservation makes STLXR fail without writing. Neighboring bytes are preserved. |
| [System](../backend/Backend/System.lean) | 6 | Hints and DMB advance PC, CLREX clears the token. SVC, BRK and UDF stop with a decoded immediate. |
| [FloatCode](../backend/Backend/FloatCode.lean), [Finite](../backend/Backend/Finite.lean), [Vector](../backend/Backend/Vector.lean) | 22 | Scalar and vector word decoding, fetched steps, register effects, tie-to-even, signed zero and one rounding for FMADD. The sum of eight CNT byte results fits in one byte and equals the original 64-bit population count. |
| [Machine](../backend/Backend/Machine.lean) | 1 | Earlier successful runs are preserved. The [probe](../backend/Backend/Probe.lean) records output stores during execution of the extended machine. |

The atomic model covers aligned single-thread data effects with explicit exclusive tokens. DMB is an event. Coherence, cross-thread ordering, progress and faults are outside the proof. The FP model uses integers scaled in minimum-subnormal units and nearest-even arithmetic for finite binary32 and binary64 operands. Unsupported operations such as division by zero and negative square roots stop. Comparison includes unordered values. NaN payload propagation, exception flags, alternative FPCR modes and an independent proof of IEEE conformance remain outside scope. The extensions are local to the suite. The original two model snapshots and the compiler sources are unchanged.

## Range and defect checks

**No new pinned compiler defect was established.** For ADRP, the checked page delta is `(target >> 12) − (pc >> 12)`. Moving from PC `0x1ffc` to `0x2000` crosses a page despite the four-byte gap. The signed range is [−1,048,576, 1,048,575] pages. Unchecked +1,048,576 encodes identically to −1,048,576, and −1,048,577 aliases +1,048,575. The checked encoder rejects both. The [reader](../compiler/reader/macho.py) rejects address-space wrap, and the [tests](../backend/test_integers.py) exercise all 2,097,152 displacements. These collisions concern the local encoder. The earlier conditional-branch and signed-cast failures remain reproducible.

The first native comparison exposed a mistake in the new Python reference. Multiplying integer zero by a negative integer before converting to double lost the negative zero bit. The reference now uses floating-point multiplication for that operation. A regression test fixes the expected bits at `0x8000000000000000`.

## Verification

Native arm64 macOS 27.2, Apple clang 21.0.0, Lean 4.33.1 and the [pinned model inputs](compiler.md). I rebuilt the unmodified port at `f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473` in the worktree from a cached seed. Stages 2, 3 and 4 produced SHA-256 `f37aa4ca5cbbe1b4918040d9661f30ea46505b922fc39527159fa13777c46789`. Verification used the matching Wave 2 AnTT facade `b9f5e5d5d7ae8b91317ce5f3d9ed4e54745245d8304ca75780d7357e95142a7c` in the private stage directories. The original signed distance executable and the checked encoder theorem retained their Wave 2 hashes.

### Source and hardware checks

- The independent assembler supplied 8,203 distinct vectors including 414 negative inputs. Strict MIR matched 7,789 nonnegative cases on the original and all 8,203 on each isolated signed-mask repair. The constant builder passed 2,048 sequences. Both linker fixtures reproduced the signed-cast failure and passed 202 cases each with the reinterpretation. The stack fixture passed 44 corrected cases.
- Apple Silicon passed all 262,144 MOVN immediate/lane pairs. The [combined probe](../backend/oracle/integers.py) occupies 997 words on one aligned 4 KiB page. The [additional instructions](../backend/oracle/wave3.py) include four atomic widths, a forced failed exclusive store, all scalar FP opcodes, the NEON reduction, two page-relative addresses and seven NZCV snapshots. The independent Python reference matched 1,553 input pairs × 337 results = **523,361 values** and the final flags.
- The signed [minimum and maximum programs](../compiler/Compiled/ChoiceWords.lean) have SHA-256 digests `3087f97d441c772ccbe2062aeb44a43e4e8c1d5bc1e0ee645693e0fc38f012b9` and `455a1a7809731055ee664f1ae12620b0e7472e24ae1750ba44bc5d75a63c6204`. AnTT rejected a wrong arm in each program and four damaged distance programs. The reader rejected 2,880 single-bit changes in the two new images and 1,600 in the distance baseline. Each change also altered the generated Lean input. Mutated images were never executed on the CPU.
- [Mixed verification](../proofs/verify.py) replayed 11 Open and 12 Foundation modules from an empty kernel, audited 18 and 22 theorems respectively, and checked 1,024 live cases covering 19,644 instructions on each. Five proof controls and all six planted model errors were detected per model.

### Lean backend

Open and Foundation each replayed all **44 backend modules**. Each passed **716 of 716** public theorem dependency checks and an empty-kernel replay including imports. The [audit](../backend/kernel.py) rejected proof shortcuts in the staged sources and checked every public theorem with `#print axioms`. Both models used only `propext`, `Quot.sound` and `Classical.choice`. There were zero `sorry` placeholders and zero custom axioms. The 716 total excludes private lemmas, the compiled-program library, the mixed-program library and intentionally failing controls.

### Model comparison

The two model executables consumed the captured Apple Silicon words and operand records. Each agreed on all 523,361 values across 1,553 runs of 980 instructions, or **1,521,940 steps per model**. The harness checked final PC, SP, NZCV, X19–X30, output slot order, the high-offset sentinel and one rotating final memory slot per run. Both models detected a redirected zero store and the five one-bit scalar controls. Each model accepted the clean statements, then rejected **57 changed encoder implementations** and **10 damaged semantic proofs**. The verifier checked each diagnostic against the expected proof line. The semantic cases cover DMB, CLREX, page addressing, high products, byte reversal, rotation, atomic add and signed maximum, scalar addition and byte counts.

### Compiled programs

[compiler/check.py](../compiler/check.py) passed on both models. Each replayed 11 modules and passed a fresh kernel replay including imports. The dependency check increased from 25 to **40 public theorems per model**, adding nine new results and auditing six existing stack and pair lemmas. Each rejected three changed words, an incorrect exit status and an incorrect step count at the exact proof lines.

All eleven signed images produced the expected exits. The [hardware harness](../compiler/hardware/native.py) verified and called the reviewed 26-, 21- and 21-word bodies on **103,175 pairs each**. All **309,525** full-width X0 comparisons and checks of X19–X29 and SP passed. This includes **206,350** new minimum and maximum calls. The two AnTT choice theorems had SHA-256 digests `c2a90356447822f63fa05a3532a1d9dfe49704abe27512badca44c677091b8ae` and `076fce8ff3d037834aa95a359dcde686bb9bb933df3f15b4593b8b9d7b74257e`, respectively.

### Python suites

Python 3.9.6, 3.13.15 and 3.15.3 each passed 145 tests across eight runs, for **435 passes with zero skips**. These comprise 5 assembler-oracle, 4 source, 26 backend, 15 reader, 8 compiler and 5 proof-driver tests, plus 41 adapter tests on each model. The backend tests flip all 31,904 bits of the linked probe individually. Each interpreter also replayed the 1,024-case recording against Python.

## Reproduction

Use the [backend prerequisites](../backend/README.md) and a local bootstrapped pin in `build/pin`. Set `OPEN` and `FOUNDATION` to the input roots. Run the [adapter setup](../backend/README.md#build-the-test-adapters) in the same shell. The checks use temporary projects within the worktree.

```sh
set -e
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp" GIT_CEILING_DIRECTORIES="$PWD/build"
export CLANG_MODULE_CACHE_PATH="$PWD/build/clang-cache" LEAN_NUM_THREADS=5
export GIT_OPTIONAL_LOCKS=0 PYTHONDONTWRITEBYTECODE=1
export MAC_PORT="$PWD/build/pin"

# Repeat this block with each Python interpreter.
for group in backend/oracle backend/source backend compiler/reader compiler proofs; do
  python3 -B -m unittest discover -s "$group"
done
for adapter in "$OPEN_ADAPTER" "$FOUNDATION_ADAPTER"; do
  A64CHECK_ADAPTER="$adapter" python3 -B -m unittest discover -s tests
done
python3 -B -m a64check replay

python3 -B proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --live --controls
for model in "$OPEN" "$FOUNDATION"; do
  python3 -B tools/controls.py "$model/arm64-model"
done
python3 -B -u compiler/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
python3 -B -u backend/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
git diff --check
```

The proof drivers generate their audit imports and run `lake env leanchecker --fresh Audit` inside each isolated project. AnTT, Lean and hardware results are separate checks. The translator, image reader and their correspondence to the physical processor remain trusted. The optional patched self-host integration in `backend/rebuild.py` is outside this run.
