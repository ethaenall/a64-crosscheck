# The distance function in the candidate

Run [the candidate check](../README.md) from the parent folder. This version
targets Foundation commit `f71c807d4` and the matching packaged binaries.
The [fixture](fixture/distance_demo.rt) computes the absolute difference
between two unsigned 64-bit integers. Its [AnTT proof](fixture/proofs.antt)
checks the intermediate program. The [Lean theorem](Compiled/Linked.lean)
checks the machine code from the executable at the call to this function.

## What changed since the earlier proof

The new binary uses signed GE in its stack checks. The unsigned comparison
in the distance calculation is unchanged. The function moved from
`0x10000c784` to `0x10000c7cc` for the first example. The call and the
branch to the overflow handler both changed. The hardware harness now
places its trap 1,312 bytes before the function.

[guard_equiv](Compiled/Distance.lean) establishes that the signed comparison
checks for enough room whenever both the incoming stack pointer and its
lower limit are below 2^63. This includes a stack pointer below 192, where
subtracting 192 would wrap as an unsigned integer. [guard_failure](Compiled/Distance.lean)
stops at the handler address before any frame stores. The handler itself
is outside the proof.

## What the proof covers

- [linked_words and nine examples](Compiled/Extracted.lean) bind addresses,
  instructions and observed returns. The driver resolves each call in the
  signed Mach-O file before comparing the recorded proof input.
- [distance_correct](Compiled/Distance.lean) quantifies over every pair of
  unsigned 64-bit arguments. With a valid frame, the function restores SP,
  returns to the incoming link, preserves all general registers except X0,
  X1 and X9, and leaves memory outside the 56-byte save area unchanged.
- [linked_correct](Compiled/Linked.lean) starts from the actual model state
  at the call and varies only the two arguments. The nine caller checks
  use fixed inputs. One expects 43 when the answer is 42 to exercise the
  other exit path.
- [The native harness](hardware/native.py) relinks the exact 26 function
  words, reads them back, and checks the result, stack pointer and X19–X29.
  The nine complete binaries run separately.

The theorem uses Foundation's model and assumes the specified memory and
register state. The extractor, assembler, machine, OS and compiler as a whole
are outside its guarantee. There is no general source-to-binary proof.
