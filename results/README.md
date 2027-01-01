# Verification on Apple Silicon

Tested on an Apple M5 Pro running macOS 27.2 with Apple Clang 21 and Lean 4.33.1. The model revisions were [Open Rattle 8483412](https://github.com/openrattleorg/rattle/tree/84834120158b500e9003f7c1b0a5cff97b80c449/arm64-model) and [Rattle Foundation df97df8](https://github.com/rattle-foundation/rattle/tree/df97df8cbe59ac4da461d405873b26126ad74f35/arm64-model).

| Profile | Seed | Functions × inputs | Cases | Steps per model |
| --- | ---: | ---: | ---: | ---: |
| Mixed | 23 | 512 × 256 | 131,072 | 3,518,487 |
| Mixed | 20261224 | 256 × 128 | 32,768 | 915,632 |
| Foundation calls | 23 | 512 × 256 | 131,072 | 5,070,080 |

For each row both Lean models agreed with the Python calculation and the native observations. Fixed inputs overlap across runs. Each case is counted once per row regardless of how many models checked it. The Foundation row repeats prior coverage. Its original checker also accepted the same observations. To reproduce, use the [commands in the main guide](../README.md) with the corresponding seed and dimensions.

All 41 tests passed with each adapter on Python 3.9.6, 3.11.15 and 3.15.3. Both sets of controls caught six deliberately introduced mistakes. Read the first differing field and the exact inputs in the [Open Rattle log](controls-open.log) and [Foundation log](controls-foundation.log). These failures are from changed copies. Neither base model exhibited them.

## Darwin lookup at error 107

The [halfword replay](../conformance/wide/README.md) compares a saved [M5 Pro capture](wide-m5.json) on macOS 27.2 with the Foundation model and a Python reference. Each clean configuration agreed on all 4,408 inputs. All 16 faulty configurations gave the expected differences, including four where only X9 changed. These checks are separate from the 0.1.1 release.

## Count the overlap

Across the two mixed runs, 480 cases repeated. The remaining 163,360 distinct cases used 738 different linked images. Ten cases were also in the specific calls run above. This comparison uses the exact instruction words, X0, X1 and initial NZCV. It says nothing about inputs that other seeds could generate or what the earlier theorem proves.

To reproduce the count, add `--record` and a fresh filename to each live command in the guide. Run the following from the source directory.

```sh
python3 tools/overlap.py mixed-23.json mixed-20261224.json --baseline calls-23.json
```

Use the full recordings as inputs. The files here contain only summaries for [seed 23](mixed-23.json), [its replay](replay-23.json), [seed 20261224](mixed-20261224.json), [calls](calls-23.json) and [overlap](overlap.json). The installed Python package reproduced the first mixed recording byte for byte. Both original project snapshots replayed it using the bundled reader.

[Mac target comparison for Foundation #717](mac-target-717/) covers the two archives, Cargo projects and recovery after a missing module.
