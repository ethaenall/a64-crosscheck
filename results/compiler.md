# Apple silicon compiler verification

Run on an Apple M5 Pro with macOS 27.2, Apple Clang 21 and Lean 4.33.1. See [the reproduction guide](../compiler/README.md), [disassembly of both functions](compiler-disassembly.txt) and [verification output](compiler-run.txt).

## Inputs

| Component | Revision or digest |
| --- | --- |
| Mac compiler port | `f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473` |
| Open Rattle model | `84834120158b500e9003f7c1b0a5cff97b80c449` |
| Foundation model | `df97df8cbe59ac4da461d405873b26126ad74f35` |
| [Source](../compiler/fixture/distance_demo.rt) SHA-256 | `7dc9993638636c094b2cbe6ec0aed30b3829ee54c0c76ec700488a63680527d5` |
| [AnTT proof](../compiler/fixture/proofs.antt) SHA-256 | `05a7e6444a71c71fdaec72f968084caeac1106ab8582bfe2f10043910c435d28` |
| Baseline theorem SHA-256 | `f6a99eea18e800ba6b2a25277de1c9a4b266cea7374d62377d2907a54e71ea53` |
| Baseline executable SHA-256 | `aa47856b95e55bc7619882cb9c6a9ab927ada54bfed9414e1a75ba1f33780479` |
| All 104 bytes of distance, SHA-256 | `62a97fa657cea526ac71600cc1c47bc84644927620e8c31d8ea588c3710325bc` |

The existing compiler and AnTT library matched their local stage 2, 3 and 4 artifacts. The verifier rebuilt the baseline program twice with separate empty logic caches. Both runs checked all 42 libraries and produced identical theorem files and executables. No compiler bootstrap was repeated for this run.

## Linked code

The baseline `BL` at `0x10000c028` calls `0x10000c784` and resumes at `0x10000c02c`. Two variants need three extra instructions to materialize an argument. Their call target moves by 12 bytes to `0x10000c790`. All nine bodies match byte for byte. A separate `otool -tvj` comparison agreed on the 456 words across the nine main and distance function pairs, counting identical instructions each time they appeared.

The result below is the modeled full-width value when distance returns. The exit status was observed by running each original signed binary. The native harness separately checks the full result on all eight distinct argument pairs, among other cases.

| Caller | Inputs | Result | Modeled steps through both functions | Native exit |
| --- | --- | ---: | ---: | ---: |
| Base | 19, 61 | 42 | 43 | 42 |
| Swapped | 61, 19 | 42 | 42 | 42 |
| Equal | 19, 19 | 0 | 42 | 42 |
| Compare against 43 | 19, 61 | 42 | 42 | 1 |
| Zero | 0, 0 | 0 | 42 | 42 |
| Cross the high bit | 2⁶³ − 1, 2⁶³ | 1 | 46 | 42 |
| Cross in reverse | 2⁶³, 2⁶³ − 1 | 1 | 45 | 42 |
| High result | 0, 2⁶³ | 2⁶³ | 43 | 42 |
| High result in reverse | 2⁶³, 0 | 2⁶³ | 42 | 42 |

## Native comparisons and failure cases

The hardware run checks 103,175 distinct pairs. The grid contributes 36,100 pairs around powers of two and the unsigned endpoints. Three additional pairs exercise the small constants in main. The seeded schedule adds 65,536 general pairs and 1,536 equal or adjacent pairs. The schedule contains 51,074 less-than, 51,398 greater-than and 703 equal pairs. In 27,526 calls the stack limit admits exactly the 192 bytes required by the function.

- AnTT rejected four changes, including a broken branch that the baseline inputs never take.
- The readback check rejected all 1,600 single-bit changes across 50 baseline words. These inputs were never executed.
- In each model, Lean rejected a wrong machine word, a false result for the mismatch case and a wrong step count. The driver requires a false proposition at the expected proof line.
- The model tests, existing mixed proofs and eight compiler proof modules build with warnings treated as errors. Each model has 25 selected theorem dependency checks. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The fresh replay also checks the imported declarations.
- The 15 new input and reader tests, 5 existing verifier tests and 41 suite tests with each model adapter passed under Python 3.9.6, 3.13.15 and 3.15.3.

These results apply to the selected functions. See [scope and assumptions](../compiler/README.md#where-the-guarantee-ends) before quoting them.
