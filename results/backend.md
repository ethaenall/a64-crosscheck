# Local ARM64 backend verification

The first milestone verifies instruction encoding and selected steps from a code buffer to execution. See [the proof guide and its assumptions](../backend/README.md), [main run](backend-run.txt) and [compiler rebuild](backend-rebuild.txt).

## Findings

1. A valid negative offset reaches a lossy conversion in the original `mask_signed`. The [smallest reproduction](../backend/oracle/repro.rt) is the frame save for X29 and X30. Strict MIR reproduced the fault separately in 12 encoders. The [repair](../backend/source/mask-signed.patch) masks at 64 bits before narrowing. AnTT also rejected the isolated old conversion at −1.
2. Both linkers use `target_off.wrapping_sub(pc) as i64` before checking branch range. A negative difference expressed as an unsigned word faults in strict MIR. The [linker change](../backend/source/link-cast.patch) requests bit reinterpretation explicitly. The fixtures reproduced the fault for the backward branch at `0x10000c790` targeting `0x10000c2ac` and for a displacement of −2⁶³.

These are checked-execution problems. Unproved builds allow truncation. The checks did not establish a native miscompilation. Both changes are candidate patches for the pinned Mac port.

## Measured results

| Check | Result |
| --- | --- |
| Rattle source | 42 logic libraries checked from scratch. AnTT theorem proved and verdict passed for an annotated standalone copy of 130 functions and methods, including all 119 instruction encoders. Five fixed instructions checked by wrappers. 128 original bodies retained. The harness changed `lsl_imm` as documented, in addition to the proposed mask fix. |
| Lean 4.33.1 | 18 backend modules, 567 public theorem dependency checks per model. Both Open Rattle and Foundation passed fresh kernel replay including imports. Only `propext`, `Classical.choice` and `Quot.sound` appeared. |
| What 567 counts | 124 word-layout results, 108 other named results, 264 batches of assembler checks, 64 batches of constant plans and 7 batches of branch cases. Counts include examples and lemmas. They do not measure the percentage of the compiler proved. |
| Apple assembler | 8,203 unique inputs across all 124 entries, including 414 negative inputs. Lean and strict MIR each matched these words. Original source matched 7,789 nonnegative cases. Both cast-order-only and standalone repairs matched all 8,203. The assembler corpus was read as data. |
| Constant plans | The unmodified `load_imm` body, using test buffer storage, matched 2,048 ordered sequences. 64 values × 32 destination codes cover every halfword occupancy pattern. Lean checked those same sequences. The all-values execution theorem excludes destination XZR. |
| Direct branches | 202 cases per extracted guard fixture, including 90 valid words and 112 rejections. Both linkers use the same cases. The Lean model also checked those cases. They cover both range endpoints, alignment, address wrap and the real call and guard words. |
| Native MOVN | All 65,536 immediate values in each of four lanes matched the full 64-bit result in X9. The signed probe's instruction words, stores and final RET were checked before execution. |
| Negative controls | AnTT rejected a changed ADD opcode and the old cast. Lean rejected a change to ADD, BL, STP, SWPAL, FADD and CNT at six corresponding field proofs. MIR detected wrong final expectations for the assembler, buffer and both branch fixtures. |
| Python | All 18 backend tests, 15 previous compiler tests, 5 proof-driver tests and 41 existing suite tests per model adapter passed on 3.9.6, 3.13.15 and 3.15.3. |

## Reproducibility

Machine used for the run was an Apple M5 Pro with macOS 27.2 and Apple Clang 21. See [the compiler inputs](compiler.md) for the model revisions. The driver verifies the Mac port commit, selected source hashes and each model's source fingerprint. The existing compiler and AnTT facade match stages 2, 3 and 4.

| Artifact | SHA-256 |
| --- | --- |
| Original `arm64.rt` | `173abd290234d90f6039c391616499a7c84f3797a5a77ed18231b72d639d6f94` |
| Mask-patched `arm64.rt` | `2f54663fc35bbf8731981cfd31cad85cb740d1d42f803115980f4d57b7a3ef6b` |
| Standalone source with contracts | `b3db401232766b462de73743bb6b98c7bec3d33ccfa90fe3f8850e403f5ccffb` |
| Encoder theorem, 4,643,230 bytes | `372bf791996e369a0c50e7b1a2f5d1b1e5b58d716edd5ce730b635833e4252b5` |
| Compiler rebuilt with both patches | `a4ad6527672dd9a9f0e2c4afdbf2e51fa53c6fb21b98db6634c484414f93c4ed` |
| Rebuilt compiler, distance theorem | `ad58052b304eae9d80db58f920ddeec14a6d332f3304724881a2d713a2ecb646` |
| Rebuilt compiler, encoder theorem | `c09c69cea2c0bf26d8bad90b03a0051465e20823510eacd03eba370896fc33be` |

Two successive builds with both patches yielded identical compiler binaries. Both the compiler and the backend MIR changed from the original. The original and rebuilt compilers emitted the **same signed distance executable**, including the 50 words used by Lean. Both observed exit 42.

The original and patched compilers produce distinct theorem files. All 25 checked distance modules recorded the same kernel source ID and different kernel build IDs across compilers (`d0725eef…` and `7704e0c7…`). The file checks retain separate SHA-256 pins for both compilers. Each compiler must produce a checked theorem, pass the verdict and reject both source controls. The comparison does not assume the two proof files are interchangeable.

The incremental integration test used that compiler in one live build session. The initial program returned 42. Changing its comparison to 43 returned 1. Swapping the arguments, restoring the original and rebuilding with no change each returned 42. Every executable passed signature verification. The builder and native integration tests use the port's unproved build mode. This result is distinct from the standalone theorem and the two Lean models.
