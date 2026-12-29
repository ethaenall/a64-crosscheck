# ARM64 integer and indirect-call verification

Local Apple Silicon run, 29 December 2026. The backend gained 33 public theorems across six proof modules and a seventh module for hardware comparisons. The proofs apply to both pinned models with the same local extension. Neither upstream checkout changed.

## Two failures reproduced

**ADR can point backwards at the first out-of-range forward label.** In the pinned Mac port, `buf.rt:241` multiplies the word displacement by four without a range check at that site. The encoder in `arm64.rt:226` keeps the low 21 bits. The largest aligned forward displacement is 262,143 words. With 262,144 words, strict MIR returned `0x10800009` for X9, the encoding for −1,048,576 bytes. At PC `0x200000`, that computes `0x100000` instead of `0x300000`. This is an isolated encoder counterexample. The run did not establish that a real caller can produce such a long patch.

Reproduce with the original pinned encoder. The return value 97 confirms the collision. The source below copies just the displacement expression from the patch site.

```sh
PYTHONPATH=backend python3 -B - "$MAC_PORT" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
from oracle.native import _interpret

repo = Path(sys.argv[1]).resolve()
source = (repo / "rattle/compiler/backend/arm64/src/arm64.rt").read_text()
test = """mod arm64;
fn main() -> u8 {
    let delta_words: i64 = 262144;
    if arm64::adr(9, delta_words.wrapping_mul(4)) == 0x10800009 { 97 } else { 1 }
}
"""
with TemporaryDirectory() as tmp:
    print(_interpret(repo, Path(tmp) / "adr", source, test))
PY
```

The isolated cast repair also matched all nine checks at word distances −262,145, −262,144, −262,143, −1, 0, 1, 262,142, 262,143 and 262,144. Masking before narrowing fixes the negative cast. It leaves the range issue intact. A caller needs to reject or expand a label reference outside [−262,144, 262,143] before encoding it. The new proof explicitly requires that bound.

**An unwritten zero looked correct.** Flipping bit 10 of `STR X9, [X2]` redirects the first result to the next slot. Both models initially returned the expected zero from empty memory. [Probe](../backend/Backend/Probe.lean) now requires the Open word or every Foundation byte to be present. Both adapters reject the one-bit control with `missing store at case 0, result 0`. Only the model receives the damaged word.

## Theorems

Each name below is relative to the namespace in its row. The audit checks each public declaration by its fully qualified name.

| Namespace | Public theorems |
| --- | --- |
| [Backend.Extra](../backend/Backend/Extra.lean) | `run_of_movn`, `run_of_mixed`, `step_of_shared`, `fetched`, `decode_br`, `decode_blr`, `decode_msub`, `decode_ubfm`, `decode_sbfm`, `decode_binary`, `decode_adr` |
| [Backend.Indirect](../backend/Backend/Indirect.lean) | `recover`, `step_adr`, `resolve_adr`, `step_br`, `step_blr`, `blr_ret` |
| [Backend.CallFrame](../backend/Backend/CallFrame.lean) | `wrapper_correct` |
| [Backend.Division](../backend/Backend/Division.lean) | `unsigned_msub`, `signed_msub`, `step_binary`, `pair_correct`, `zero_divisor`, `signed_overflow` |
| [Backend.Bitfields](../backend/Backend/Bitfields.lean) | `step_ubfm`, `step_sbfm`, `left`, `step_lsl`, `right`, `step_right`, `step_extend` |
| [Backend.Negative](../backend/Backend/Negative.lean) | `branch_fields`, `adjacent_formats` |

The kernel also checks 15 private helper theorems. These are `Extra.{readField, notRet, adrHigh, adrFields}`, `Indirect.target`, `Bitfields.move` and `CallFrame.{follow, append, epilogue, save_state, restore_state, entry, body, save_other, preserved}`.

### What each proof assumes

- **Decoding.** For each generated form, the shared decoder rejects it, the MOVN rule misses and the local parser recovers its fields. Existing successful steps and runs retain priority. The 12 forms are ADR, BR, BLR, UBFM, SBFM, MSUB, UDIV, SDIV, LSLV, LSRV, ASRV and RORV. The data operations use 64-bit registers. ADRP is a rejection control.
- **Addresses.** ADR accepts signed byte displacements in [−2²⁰, 2²⁰−1], including unaligned data targets. Label resolution assumes a successful lookup, indices below 2⁶³, an aligned image that fits in 64 bits, an in-bounds patch and no later write to that site. Target address arithmetic is modular. The proof does not establish that a target is mapped. The [Mach-O reader](../compiler/reader/macho.py) separately rejects wrapping addresses, misaligned instruction PCs and either nonzero relocation field in the linked text section.
- **Calls.** BLR reads its target before updating X30, including BLR X30. Exact return targets must be below 2⁵⁵ for Open and 2⁶⁴ for Foundation. The wrapper assumes its code is loaded, X16 points to a RET leaf, and SP has 16 bytes of space below it. It executes STP with pre-indexing, sets FP, calls the leaf, returns, restores SP, executes LDP with post-indexing and returns through the saved link. All registers, SP, flags, code and memory outside that frame survive. This leaves arbitrary callees and memory faults open.
- **Arithmetic.** The remainder pair in `ops.rt:402–406` writes the quotient to X2, reads the original X0 in MSUB and leaves the remainder in X0. The signed case uses truncation toward zero. Zero divisors give quotient zero and the dividend as remainder. INT64_MIN divided by −1 gives INT64_MIN and remainder zero. These are machine results. The compiler's earlier panic branch, saturation and narrow integer paths require separate proofs.
- **Bitfields.** Both wrapping insertions and ordinary extractions use the masked six-bit fields. The alias proofs include a zero-count MOV, immediate shifts and signed and unsigned extension from 8, 16, 32 and 64 bits. Variable counts use the low six bits.
- **Negative cases.** The kernel checks 704 fixed-field changes across both branch forms and all 32 register codes, plus six adjacent encodings involving ADRP, width or the N bit. Separate layout controls alter 12 encoder definitions and require errors on exactly the intended proof lines.

## Hardware comparison

The [probe generator](../backend/oracle/integers.py) verifies the signed Mach-O and compares all 213 linked words with independently constructed instruction words before native execution. Python checks the 83 outputs per input pair. Both model executables receive the same 210 linked body words, excluding the NZCV setup, readback and final harness return. BR skips one word. Each model executes 209 steps per case, or 324,577 total. These are model counts.

The schedule combines the Cartesian product of 23 boundary values with 1,024 seeded pairs (`0xD63F`). All 1,553 pairs are distinct. It cycles through all 16 NZCV values. Cases include 0, −1, both signed limits, sign transitions, shifts at 0, 63, 64 and 65, wrapping bitfields, both ADR endpoints, BLR X16 and X30, and a scaled doubleword store and load at byte offset 32,760. The native harness checks NZCV and the last store. The models also check the final PC, SP and X19–X30 using synthetic addresses.

[Python tests](../backend/test_integers.py) cover every signed 21-bit ADR displacement with a rotating destination, flip all 6,816 individual bits in the expected probe image as data and damage each of the 83 output positions. [Reader tests](../compiler/reader/test_macho.py) exercise all 32 individual bit changes in ADR and BL, relocation metadata, alignment and address bounds.

A separate `otool -tvj` comparison agreed on every linked instruction at the expected address. The 852 probe bytes had SHA-256 `0ba7996f766c84b0305740714044c2e7515be4487603ee046511aee5ee6c2ab1`. All 6,816 single-bit changes to an in-memory copy of the signed image were rejected at the correct word. No mutated native code ran.

[Assembler tests](../backend/oracle/test_oracle.py) pair 11 encodable immediates with 11 rejected neighbors. They cover both ADR endpoints, doubleword offsets 32,759, 32,760 and 32,768, pre- and post-indexed pairs from −512 through 504 including misalignment, and shifts or bitfield endpoints 63 and 64.

## Local verification

macOS 27.2 arm64, Apple Clang 21.0.0, Lean 4.33.1 (`819816b2`), Lake 5.0.0-src+819816b. See the [input revisions](compiler.md#inputs) and [model source hashes](../backend/kernel.py). The local Mac checkout failed the clean-input check. An isolated copy at `f7f6996d` with the existing bootstrap inputs reproduced the pinned compiler SHA-256 `f37aa4ca5cbbe1b4918040d9661f30ea46505b922fc39527159fa13777c46789` at stages 2, 3 and 4. The original checkout was left alone.

| Check | Observations |
| --- | --- |
| Baseline at `12f5acf` | 18 backend modules and 567 public theorem audits per model, six encoder controls. 38 Python tests plus 41 tests per adapter. Compiler and mixed-proof gates passed. |
| Python | 5 oracle, 4 source, 18 backend, 13 reader, 6 compiler and 5 proof tests. Another 41 tests ran with each adapter. All 133 executions passed without skips on each of Python 3.9.6, 3.13.15 and 3.15.3. All three replayed the 1,024-case sample. |
| Mixed proofs | Open 11 modules and 18 key theorems, Foundation 12 and 22. Fresh kernel replay, 1,024 live cases and 19,644 model steps each. All five damaged specifications failed per model. Independent controls caught all six planted model errors per checkout. |
| Compiler | Two clean builds with 42 logic libraries each. Four incorrect sources rejected. Nine signed builds with identical 104-byte callees. All 1,600 one-bit mutations rejected. Both models passed fresh replay of eight modules, 25 audited theorems and three proof controls each. All 103,175 native results matched with X19–X29 and SP checked. |
| Encoder crosschecks | 8,203 assembler vectors including 414 negative inputs, 7,789 original strict MIR comparisons and 8,203 per repair. 2,048 constant sequences, 202 direct-branch cases per linker with 112 rejections and all 262,144 MOVN immediate/lane pairs. AnTT checked 42 libraries, 130 functions and methods and five fixed words. |
| Integer probe | All 128,899 hardware results matched Python and each model. Both models rejected the redirected zero store. |

The [kernel audit](../backend/kernel.py) retained all 567 original names on each model. Both 600-line `#print axioms` reports had SHA-256 `732bfec643e5a168fa350a2f842855d35d93cabb8f36a586f636647f770ab88a`. The suite found zero `sorry` and zero custom axioms. The only dependencies are the same three Lean standard axioms as at baseline.

```text
PASS open 25 modules, 600 theorem audits, ['Classical.choice', 'Quot.sound', 'propext']
PASS foundation 25 modules, 600 theorem audits, ['Classical.choice', 'Quot.sound', 'propext']
PASS open replay including imports from an empty kernel
PASS foundation replay including imports from an empty kernel
PASS Lean rejected 12 changed opcodes at the expected field proofs
```

The pinned compiler and a cached patched compiler (`a4ad6527`) also passed the port's smoke, feature, register, remainder, thread-stack and two cast checks at baseline and optimized settings. Each passed the debug-info refusal checks and five incremental builds with exits 42, 1, 42, 42 and 42. These runs used `--unproved`. The sandbox denied IPv4 and IPv6 loopback binding, so the optional socket regression and full `backend/rebuild.py` run were excluded.

### Reproduce

Use the [backend prerequisites](../backend/README.md#reproduce-locally) and the [adapter build instructions](../backend/README.md#build-the-test-adapters). Set `MAC_PORT`, `OPEN` and `FOUNDATION` to the three local inputs. Run the adapter setup in the same shell. Run from the suite root with the pinned Lean bin directory on PATH.

```sh
set -e
mkdir -p build/tmp
export TMPDIR="$PWD/build/tmp" GIT_CEILING_DIRECTORIES="$PWD/build"
for group in backend/oracle backend/source backend compiler/reader compiler proofs; do
  python3 -B -m unittest discover -s "$group"
done
for adapter in "$OPEN_ADAPTER" "$FOUNDATION_ADAPTER"; do
  A64CHECK_ADAPTER="$adapter" python3 -B -m unittest discover -s tests
done
python3 -B -m a64check replay
python3 -B proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --live --controls
python3 -B compiler/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
python3 -B backend/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
python3 -B tools/controls.py "$OPEN/arm64-model"
python3 -B tools/controls.py "$FOUNDATION/arm64-model"
```

The translator, hardware harness, reader and linker are tested empirically. The proofs apply to the specified encodings and execution fragments. There is no compiler-wide correctness claim.
