# ARM64 memory, conditional execution and nested calls

Local Apple Silicon verification on 29 December 2026. The baseline is [Wave 1](arm64-proofs.md). The backend now has **642 public theorems in 33 modules per model**, up from 600 in 25. The 42 new public theorems use the same sources for Open and Foundation. Nine additional private helpers are outside that count.

## What failed

1. **Conditional labels can silently branch in the opposite direction.** In the pinned Mac port, `buf.rt:232–240` passes the word difference to CBZ, CBNZ and B.cond without checking its signed 19-bit range at that site. The [strict MIR fixture](../backend/bufcheck.py) returned 97 on the original source. At +262,143 words, CBZ X9 produces `0xb47fffe9`. At +262,144 it produces `0xb4800009`, meaning −262,144 words. The matching overflow words are `0xb5800009` for CBNZ X9 and `0x54800000` for B.EQ. At PC `0x200000`, the taken target is `0x100000` instead of `0x300000`. Lean proves both first-overflow collisions and an always-taken CBZ XZR counterexample. A patcher should reject or expand branches outside [−262,144, 262,143] words. The test does not establish that an emitted function reaches this size.
2. **Deep FP-relative stack slots fault in strict MIR.** With a 512-byte frame, FP−264 is SP+248, scaled slot 31 for a doubleword. The original `CodeBuf.stack_offset` in `buf.rt:397` raises `LossyCast` on `off as u64` before the wrapping addition. Extracting the method with only its frame field and changing the cast to `off.cast_unsigned()` passed 44 cases across all four widths, including misalignment, underflow, the −256 cutoff and scaled slots 4095 and 4096. The regular `load_at` and `store_at` paths check their immediate limits. This finding concerns the checked interpreter. It does not demonstrate a wrong native memory access.
3. **The local Mach-O reader accepted inconsistent text metadata.** [Reader tests](../compiler/reader/test_macho.py) now reject either local or external relocation attributes even with both relocation fields clear. They also reject a file offset violating the declared alignment despite an aligned VM address and consistent segment-relative offsets. The [reader](../compiler/reader/macho.py) resolves compare and test branches with signed, scaled displacements and rejects wrapping targets. These checks apply to the suite's linked images. No linker output defect was established.

Both new compiler counterexamples used isolated fixtures. The compiler and model inputs remained untouched.

## Public theorem inventory

Names are relative to `Backend.<module>`. Counts exclude the earlier results for X-register CBZ/CBNZ, the compiler's variable-length `load_imm` plan, and the one-frame indirect wrapper.

| Module | Added | Theorems |
| --- | ---: | --- |
| [Bytes](../backend/Backend/Bytes.lean) | 4 | `pack_bit`, `byte_update`, `store_effect`, `reload` |
| [Access](../backend/Backend/Access.lean) | 2 | `run_of_extra`, `fetched` |
| [Dispatch](../backend/Backend/Dispatch.lean) | 1 | `miss` |
| [Memory](../backend/Backend/Memory.lean) | 11 | `signed_offset`, `scale`, `unscaled`, `decode_scaled`, `decode_indexed`, `step_scaled`, `step_indexed`, `spill_reload`, `step_ldr64`, `step_str64`, `reserved` |
| [Pairs](../backend/Backend/Pairs.lean) | 4 | `offset`, `byte_range`, `decode_pair`, `step_pair` |
| [RoundTrip](../backend/Backend/RoundTrip.lean) | 3 | `stp_post`, `ldp_pre`, `decode_testBit` |
| [Select](../backend/Backend/Select.lean) | 7 | `conditions`, `decode_select`, `step_select`, `discard`, `step_cset`, `decode_cbW`, `step_cbW` |
| [TestBranch](../backend/Backend/TestBranch.lean) | 5 | `target14`, `width`, `step_testBit`, `wrap19`, `wrong_target` |
| [Wide](../backend/Backend/Wide.lean) | 2 | `reconstruct`, `materialize` |
| [CallFrame](../backend/Backend/CallFrame.lean) | 2 | `aligned_save`, `nested` |
| [Probe](../backend/Backend/Probe.lean) | 1 | `recorded_run` |

The private helpers are `CallFrame.call_state`, `Dispatch.{field_bits,numeric,num}`, `Memory.{widths,valid_access,untag}`, `Pairs.exec_pair` and `Wide.first`.

## What the proofs cover

- **Decoder priority.** The original step, MOVN and Wave 1 rules retain priority. The new decoder runs only when those rules miss. The lifted Mac encoders supply LDR/STR at four widths, LDUR/STUR, four pair forms, CSEL, CSET, X-register CBZ/CBNZ and the wide moves. Local encoders supply the other select forms, direct sign-extending loads, single-register pre/post-indexing, STP post-index, LDP pre-index, W-register CBZ/CBNZ and TBZ/TBNZ. Both pinned decoders already implement 64-bit pairs and test-bit branches.
- **Memory.** Unsigned byte offsets must be multiples of the transfer size, up to 4095 units. Signed single offsets are −256 through 255 bytes. Doubleword pairs span −512 through 504 bytes in steps of eight. Post-indexing uses the old address, pre-indexing the updated address. Writeback excludes overlapping general-purpose base and data registers. LDP also requires distinct destinations. Register 31 denotes SP as a base and zero as data. The byte proofs cover straddling writes, preserved neighboring bytes, truncation, zero extension and sign extension to X or to W followed by upper-half clearing.
- **Model limits.** Foundation maps bytes. Open maps words, so the byte view uses aligned eight-byte cells. Mixing this view with shared Open doubleword operations assumes those wider operations are aligned. Use untagged addresses with space for the entire transfer and an aligned SP. Missing data reads as zero. There are no memory fault, concurrency, MMIO or translation proofs.
- **Conditions and constants.** All 256 condition/NZCV combinations agree with an explicit truth table, including AL and NV. The 64-bit select family leaves NZCV unchanged and discards XZR writes. Compare branches use signed imm19. TBZ/TBNZ use signed imm14 (−8192 through 8191 words) and split the index across bit 31 and bits 23–19. The four-word wide plan starts with MOVZ or MOVN and replaces the upper three lanes with MOVK. It works for every 64-bit value and X0–X30. The compiler's existing one-to-four-word plan remains separately proved.
- **Calls.** For any finite chain of `n` loaded save/BL/restore blocks ending in RET, execution takes `6n+1` steps, restores all registers including FP/LR, SP, NZCV and code, returns to the original link and preserves memory outside the `16n` bytes below SP. Each BL must fit. Entry SP must be aligned with enough space. SP, links and return sites must satisfy the model limits (2⁵⁵ for Open and 2⁶⁴ for Foundation). This theorem covers that block shape, not arbitrary callees or the full compiler.

## Differential checks

The [probe](../backend/oracle/integers.py) and its [scalar instructions](../backend/oracle/scalars.py) exercise the original integer sequence and the following additions.

- All four 64-bit selects across all condition codes, CSET, a discarded XZR write, both widths of CBZ and CBNZ, and complementary TBZ/TBNZ pairs for bits 0, 1, 7, 15, 30, 31, 32, 33, 47, 62 and 63.
- Byte, halfword and word reloads, signed results in W and X, overlapping stores, a halfword crossing an eight-byte boundary, writeback at −256 and +255, a pair at −512, and two simultaneous stack frames with a third block containing RET.
- Eleven constants, each built twice using the two seeds. They include zero, all ones, the signed extrema, three alternating patterns and one nonzero halfword in each of the four positions.

The reader verified the signature and all 610 linked words before native execution. A separate `otool -tvj` comparison matched all addresses and words. The 2,440 probe bytes had SHA-256 `9aedb483ccfdd54ac041a4c85b2b12204e23d2c78f03affd1b2da6e91190b7dc`.

| Check | Local result |
| --- | --- |
| Apple Silicon against Python | 23 × 23 boundary pairs plus 1,024 pairs from seed `0xd63f`, cycling all 16 NZCV inputs. All 1,553 × 214 = **332,342** results, final flags and the slot at byte offset 32,760 matched. |
| Each extended model against the same capture | 607 linked body words after excluding MSR, MRS and the outer RET. Fourteen words skipped per input. All 593 × 1,553 = **920,929** steps per model completed with matching output, final PC, SP, NZCV, X19–X30 and the high slot. |
| MOVN on Apple Silicon | 262,144 immediate and lane combinations for X9. |
| Reader and transcript controls | All 19,520 one-bit changes to the probe words rejected at the right address. All 214 changed result positions detected. No altered native instructions executed. |
| Model controls | Six per model. Redirecting a zero store failed at its exact slot. Changing CSINC, LDRSB or MOVK yielded the predicted wrong value. Changing the width of CBZ or the bit-32 TBZ broke the final state. |
| Branch arithmetic | All 4,194,304 compare/test target checks passed across every signed displacement, both branch senses and either both compare widths or all 64 test bits. The ADR regression still covers all 2,097,152 byte displacements. |

The first larger probe timed out. The [observer](../backend/Backend/Probe.lean) now reads every model result immediately after its store and checks the store order. Each Foundation result requires all eight bytes to be present. The observer rechecks one rotating slot in final memory per input, covering every slot at least seven times, plus the high slot every time. It could miss a later overwrite of an unsampled slot on a particular input. The native harness reads all final outputs. `recorded_run` proves that recording stores leaves the final model state unchanged.

## Verification environment

Native arm64 macOS 27.2, Apple clang 21.0.0 and Lean 4.33.1. The [pinned model inputs](compiler.md) and the original Mac port revision `f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473` were used locally. A cached compiler seeded an isolated rebuild from the unmodified sources. Stages 2, 3 and 4 all produced SHA-256 `f37aa4ca5cbbe1b4918040d9661f30ea46505b922fc39527159fa13777c46789`. The signed 24 + 26 word example retained SHA-256 `aa47856b95e55bc7619882cb9c6a9ab927ada54bfed9414e1a75ba1f33780479` and exited 42.

| Gate | Result |
| --- | --- |
| Assembler and strict MIR | 8,203 distinct vectors including 414 negative inputs. The original passed 7,789 nonnegative comparisons. Both isolated cast repairs passed all 8,203 each. The assembler also accepted 26 boundary cases and rejected their 26 invalid neighbors. |
| Compiler helpers | 2,048 `load_imm` sequences across 16 lane occupancy patterns and 32 register codes. Both linker guard fixtures reproduced the original signed cast failure. Each passed 102 nonnegative cases and 202 with the reinterpretation. |
| AnTT | 42 logic libraries, 130 functions and methods, five fixed words. The changed ADD opcode and the old signed cast failed. Encoder theorem SHA-256 `372bf791996e369a0c50e7b1a2f5d1b1e5b58d716edd5ce730b635833e4252b5`. |
| Mixed model checks | Open replayed 11 modules and audited 18 theorems. Foundation replayed 12 and audited 22. Both passed fresh replay and 1,024 live cases with 19,644 steps each. Each rejected five incorrect specifications. A separate 512-case run caught six planted model errors per checkout. |
| Compiler | Two builds with separate logic caches, 42 libraries each. Four incorrect programs rejected, nine signed images with identical 104-byte callees, 1,600 single-bit changes caught. Both models passed fresh replay of eight modules with 25 theorem audits and three negative proofs each. All 103,175 native full-width results matched with X19–X29 and SP checked after every call. |
| Python | 5 oracle, 4 source, 24 backend, 15 reader, 6 compiler and 5 proof tests, then 41 tests per adapter. All 141 executions passed without skips on each of Python 3.9.6, 3.13.15 and 3.15.3. Each version also replayed the 1,024-case recording. |

### Kernel evidence

The [backend audit](../backend/kernel.py) replays modules, checks one `#print axioms` result per public theorem and runs `lake env leanchecker --fresh Audit` from an empty kernel. Both models passed the fresh replay of all 33 backend modules and their imports. Each passed all 642 dependency checks with zero `sorry` and zero custom axioms. The only dependencies were `propext`, `Quot.sound` and `Classical.choice`.

| Report | Lines | SHA-256 |
| --- | ---: | --- |
| Open | 642 | `cf2d8df6003509c5605371ccf9bbc07e75fdc208240d4333724941faee7bd112` |
| Foundation | 642 | `6ed81ba42780663a8258d7a27aaba63b951b4bf870a8b53f95e695c0c47bf0be` |
| Either report with the 42 additions removed | 600 | `732bfec643e5a168fa350a2f842855d35d93cabb8f36a586f636647f770ab88a` |

The filtered reports exactly reproduce Wave 1. The only difference between the full reports is `CallFrame.aligned_save`, which additionally depends on `Classical.choice` on Open.

The 26 deliberately damaged encoders failed at their expected proof lines on both models. The 14 additions each flip one bit. They cover scaled and unscaled load/store, three pair forms, CSEL, CSET, CBZ, CBNZ and all three wide moves. All 14 also failed when tested one at a time. The control first compiles an unchanged implementation against the same layouts.

The isolated checks exposed a weakness in the original diagnostic count. Setting bit 15 in STP or LDP forces the low displacement bit high. Lean reports the impossible universal requirement `offset_words[0] = true`, while two other proofs each produce two `False` goals. A global count of contradictions hid this difference. The revised check matches every goal to its own proof line.

## Reproduce locally

Use the [backend prerequisites](../backend/README.md#reproduce-locally). Set `MAC_PORT` to the prepared Mac compiler checkout, `OPEN` and `FOUNDATION` to the local model roots containing `arm64-model`, and run the [adapter setup](../backend/README.md#build-the-test-adapters) in the same shell. Run from the suite root with the pinned Lean tools on PATH.

```sh
set -e
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp" GIT_CEILING_DIRECTORIES="$PWD/build"
export CLANG_MODULE_CACHE_PATH="$PWD/build/clang-cache" LEAN_NUM_THREADS=5
export GIT_OPTIONAL_LOCKS=0 PYTHONDONTWRITEBYTECODE=1

# Repeat these checks with each Python version first on PATH.
for group in backend/oracle backend/source backend compiler/reader compiler proofs; do
  python3 -B -m unittest discover -s "$group"
done
for adapter in "$OPEN_ADAPTER" "$FOUNDATION_ADAPTER"; do
  A64CHECK_ADAPTER="$adapter" python3 -B -m unittest discover -s tests
done
python3 -B -m a64check replay

# Run once with both models.
python3 -B proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --live --controls
python3 -B -u compiler/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
python3 -B backend/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
for model in "$OPEN" "$FOUNDATION"; do
  python3 -B tools/controls.py "$model/arm64-model"
done
```

The stack-offset fixture and stricter per-proof diagnostic check were added after the full backend process started. Both passed separately and are now part of `backend/check.py`. To reproduce both findings without a full replay, run the following with the same inputs.

```sh
PYTHONPATH=backend python3 -B - "$MAC_PORT" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import bufcheck

repo = Path(sys.argv[1]).resolve()
with TemporaryDirectory() as tmp:
    bufcheck.branch_limits(repo, Path(tmp) / "branches")
    bufcheck.stack_offsets(repo, Path(tmp) / "slots")
PY
```

The results concern the specified encodings, extended models and loaded programs. The translator, reader and hardware harness are tested separately. This run did not include the optional patched self-host integration in `backend/rebuild.py`.
