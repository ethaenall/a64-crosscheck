# Proving the code Rattle emitted on Apple silicon

The [Rattle program](fixture/distance_demo.rt) computes the unsigned distance between two 64-bit numbers. The [AnTT proof](fixture/proofs.antt) checks both subtractions and the result at Rattle's intermediate representation. A separate [Lean theorem](Compiled/Distance.lean) proves the same result for the 26 ARM64 instructions in the linked macOS executable. Both proofs quantify over **every pair of unsigned 64-bit inputs**.

A caller that always returned 42 could pass the first example. One of the nine builds therefore compares the correct answer, 42, against 43. Both Lean and the native run must follow the other branch and return 1. The hardware test also reads all 64 bits of the function result, including values too large to fit in a process exit status.

The [minimum](fixture/minimum.rt) and [maximum](fixture/maximum.rt) fixtures each emit a 21-word function. [Choice](Compiled/Choice.lean) proves all inputs through the unsigned comparison, both arms, the join and RET. [ChoiceLinked](Compiled/ChoiceLinked.lean) discharges the entry conditions at each actual call. Each callee returns in 18 steps and preserves every general register except X0 and X9. The [Wave 3 results](../results/arm64-proofs-w3.md) distinguish the universal callee claims from the two fixed 39-step caller executions.

## What Lean checks for distance

| Claim | Evidence |
| --- | --- |
| Match the signed executable | [linked_words](Compiled/Extracted.lean) equates the 24 words of main and all 26 words of distance with the arrays used in the proofs. |
| Compute the right distance | [distance_correct](Compiled/Distance.lean) uses each model's own fetch, decoder and execution rules. It proves the result, final comparison flags, final RET and state preservation. |
| Reach a valid call | [linked_correct](Compiled/Linked.lean) starts with the state reached by the real BL in the model and varies only X0 and X1. It discharges the code, stack and address assumptions for every pair. |
| Return to the right place | [main_calls, distance_back and main_returns](Compiled/Caller.lean) check the baseline call at step 10, return to main at step 32, and final return at step 43. |
| Follow both paths | [Nine concrete executions](Compiled/Extracted.lean) check the inputs, link, result, return PC, SP, FP, LR and X19–X22 at the [specified checkpoints](Compiled/Observe.lean). |
| Handle stack limits | [Guard proofs](Compiled/Caller.lean) cover 176, 368 and 384 bytes of available space. [guard_failure](Compiled/Distance.lean) proves the callee's failed unsigned comparison reaches the exact handler address before it stores anything. |

The natural-number contract is `(a − b) + (b − a)`, where subtraction stops at zero. One difference is always zero. The machine uses the unsigned carry flag to choose a subtraction that cannot underflow. For `a < b` it takes 22 instructions including RET. For `a ≥ b` it takes 21. Equality takes the second path. The same proof covers a relocated copy whenever its instruction words match.

The callee needs `X28 + 192 ≤ SP` in natural numbers, plus the model's address bounds. It restores SP, returns to the incoming link, preserves every general register except X0, X1 and X9, and leaves memory outside `[SP − 56, SP)` unchanged. [Stack.lean](Compiled/Stack.lean) covers the frame pointer, link and two register-pair spills. Both models share decoder code. [Foundation](foundation/Pair.lean) models individual bytes. [Open Rattle](open/Pair.lean) models words and address tags, with SP and the return address below 2⁵⁵ for this proof.

## Replay the archived instructions

With trusted checkouts of the [pinned models](../results/compiler.md), Python 3.11+ and Lean 4.33.1, run this from the suite root on macOS or Linux.

```sh
python3 -IBu compiler/check.py --replay --open "$OPEN" --foundation "$FOUNDATION"
```

This rebuilds the proofs of the recorded words in both models. For each model it audits 40 theorems and requires Lean to reject three altered instructions, a false exit status and an incorrect step count. These frame proofs require no stack alignment hypothesis. Newer Open Rattle memory rules are covered separately for [mixed calls](../proofs/README.md). Replay does not build or run a new Rattle program.

## Reproduce locally

Use trusted local copies of the [tested inputs](../results/compiler.md), an already [bootstrapped Apple silicon port](https://github.com/rattle-foundation/rattle/blob/f7f6996d2b0b69cbd5a3ba40d6983a1372cc2473/rattle/bootstrap/macos/README.md) with all three final stages, native Python 3.9 or newer, Xcode Command Line Tools and Lean 4.33.1 on PATH. From the suite root run

```sh
python3 -B -m unittest discover -s compiler/reader
python3 -B -m unittest discover -s compiler
python3 -B compiler/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
```

The model paths can point to a checkout or its `arm64-model` directory. The driver uses private temporary build directories and the supplied compiler's `prove_macos.py`. It checks the compiler and AnTT library against stages 2–4, checks the 42 logic libraries in two fresh caches, and requires identical baseline theorem files and executables. Four incorrect distance programs and a wrong arm in each selection program must fail at the expected proof obligations.

[build_cases.py](build_cases.py) checks the macOS signature and extracts the little-endian instruction words from `__TEXT,__text`. It resolves the actual BL relative to its own address. It regenerates [Extracted.lean](Compiled/Extracted.lean) with the executable digests, addresses and words and checks the entire file against the reviewed snapshot. A changed compiler output stops the run for review. The verifier also changes each bit in the two baseline functions in memory and requires every change to affect the proof input and fail the word comparison.

[choices.py](choices.py) reads each signed selection image and requires exact agreement with [ChoiceWords.lean](Compiled/ChoiceWords.lean). It checks all 2,880 one-bit changes to these two callers and callees. The source contracts use natural-number subtraction with a floor at zero, so `a − (a − b)` specifies minimum and `a + (b − a)` specifies maximum.

[check.py](check.py) rebuilds both models, the original model tests and the proofs with warnings treated as errors. It replays the proof modules, checks axiom dependencies and reruns `leanchecker --fresh` including imports. Separate controls must fail on three changed instructions, a wrong status and a wrong execution length. Only after these checks does the driver run the eleven Rattle executables and the [native harness](hardware/native.py). The harness statically links each reviewed body, reads back its words, checks the call target and compares X0 against Python's `abs(a - b)`, `min(a, b)` or `max(a, b)` while checking X19–X29 and SP.

## Where the guarantee ends

The two proof systems check the same mathematical contract separately. The trusted build driver, file reader and comparison code connect them. There is no general proof that the Rattle compiler preserves every program, or that a physical CPU implements the Lean models. The concrete main runs begin at the compiled function, after the loader and startup code. No proof covers the runtime overflow handler, OS faults, pointer authentication, concurrency or timing. Guard failure means that the machine's comparison fails. Subtracting 192 from an SP below 192 could wrap. The native harness exercises valid frames only and substitutes a trap at the handler displacement.

See the [local results](../results/compiler.md) and [credits](../NOTICE).
