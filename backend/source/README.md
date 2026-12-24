# Rattle encoder source contracts

Run from this folder on Apple Silicon with a local Rattle checkout containing
`build/rattle` and `rattle/bootstrap/macos/prove_macos.py`. Give the driver an
empty output folder so no prior theorem, logic cache or executable can count as
evidence.

```sh
python3 -B -m unittest test_contracts
python3 -B contracts.py /path/to/checkout /path/to/empty-output
```

The driver annotates a private copy of `rattle/compiler/backend/arm64/src/arm64.rt`.
It runs Rattle's AnTT theorem checker and verdict, checks the native signature,
and runs a small program expecting the backward branch `b_rel(-1)` to encode
as `0x17ffffff`. Success returns 42. The output folder contains the annotated
source, proof file, theorem, native executable and logs.

## What the contracts establish

All 119 public instruction encoders have arithmetic postconditions over every
value of the declared inputs, including out-of-range fields. Five fixed
instruction words have separate constant checks. Eleven helper functions and
methods cover register indexing, bit packing, floating-point precision,
condition codes, width conversions and signed masking. For example, the ADD
register layout uses a fixed opcode plus independently positioned register
numbers reduced modulo 32. Each formula is specified separately from the
source body. The proof concerns instruction words, including truncation rules.
The assembler oracle separately tests whether the layouts match the ISA.

Of 130 functions and methods, 128 keep their bodies unchanged. The proposed
`mask-signed.patch` modifies only `mask_signed`. It is checked against the
private candidate, never applied to the checkout. The mask is formed before
the narrowing cast. The postcondition is the low `min(bits, 32)` bits for every
signed 64-bit value and every unsigned 32-bit width. A literal maximum and
checked shifts and subtraction make the candidate usable without core library
wrappers.

The standalone harness also omits two enum derive attributes and substitutes
checked subtraction for the two `wrapping_sub` calls in `lsl_imm`. Both extra
underflow obligations are proved because the shift count is masked to six
bits. Those edits are confined to the harness.

The two negative controls require rejection at the expected proof goal.
One changes ADD's opcode. The other isolates the source's original
`(v as u32) & mask` expression and requires a counterexample at `v = -1`.
A compiler crash, parser error or missing library fails the run.

Rattle's verdict here covers the standalone program's MIR. Running the native
binary is a smoke test. These source contracts do not establish instruction
execution semantics, full compiler lowering correctness or equivalence of
Rattle's emitted native executable to its MIR.
