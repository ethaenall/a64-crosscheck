# Verification of the mixed-function proof

On macOS 27.2, Apple M5 Pro, Lean 4.33.1. The exact [model revisions and recording digests](README.md) apply here. Reproduction instructions are in the [proof guide](../proofs/README.md).

## Kernel and regression checks

The 12 Foundation modules include the proof of compatibility with #293. Open Rattle uses 11 modules. They share 10 modules, and each has its own frame proof. The audit counts refer to selected public theorems on each build. The negative controls require the source specification to compile before the corresponding branch proof is rejected.

```text
PASS foundation: 12 modules replayed, 22 theorem audits, axioms ['Classical.choice', 'Quot.sound', 'propext']
PASS foundation: fresh kernel replay including imports
PASS open: 11 modules replayed, 18 theorem audits, axioms ['Classical.choice', 'Quot.sound', 'propext']
PASS open: fresh kernel replay including imports
PASS foundation live sample.json: 1024 cases, 19644 steps (addresses, linked words, result, flags, step count, machine state)
PASS open live sample.json: 1024 cases, 19644 steps (addresses, linked words, result, flags, step count, machine state)
REJECTED foundation: inverted EQ
REJECTED foundation: LT ignores signed overflow
REJECTED foundation: CS excludes equality
REJECTED foundation: CBZ checks only 32 bits
REJECTED foundation: wrong fall-through count
REJECTED open: inverted EQ
REJECTED open: LT ignores signed overflow
REJECTED open: CS excludes equality
REJECTED open: CBZ checks only 32 bits
REJECTED open: wrong fall-through count
```

## Live comparison with the formal definitions

Each schedule ran once on the processor and the same observations were checked against both models. The 294,912 comparisons include the original 131,072 calls cases and overlapping fixtures. The two mixed schedules have [163,360 distinct cases](overlap.json). Step counts are model instructions. Every captured address satisfied the bounds for its model and was omitted from the recording.

```text
PASS foundation live wheel-mixed.json: 131072 cases, 3518487 steps (addresses, linked words, result, flags, step count, machine state)
PASS open live wheel-mixed.json: 131072 cases, 3518487 steps (addresses, linked words, result, flags, step count, machine state)
PASS foundation live current-second.json: 32768 cases, 915632 steps (addresses, linked words, result, flags, step count, machine state)
PASS open live current-second.json: 32768 cases, 915632 steps (addresses, linked words, result, flags, step count, machine state)
PASS foundation live current-calls.json: 131072 cases, 5070080 steps (addresses, linked words, result, flags, step count, machine state)
PASS open live current-calls.json: 131072 cases, 5070080 steps (addresses, linked words, result, flags, step count, machine state)
```

## Clean integrations and driver tests

Both patches applied to the original snapshots and to snapshots with the earlier reader. Each combination built the model and its Lean tests before proof replay. The combined builds also passed the reader tests.

```text
open proof only 11 proof modules passed
open proof + reader 11 proof modules passed
foundation proof only 12 proof modules passed
foundation proof + reader 12 proof modules passed
```

Python 3.9.6, 3.13.15 and 3.15.3 each passed the five verifier tests and the 41 existing suite tests with each model reader. No hosted CI ran.
