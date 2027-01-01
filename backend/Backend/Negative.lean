-- SPDX-License-Identifier: Apache-2.0
import Backend.Extra

/-! Negative controls for the local decoder. A single fixed-bit change
must never be silently accepted as the original form. The checks concern
the local rules only, independent of what other ISA subsets implement. -/
namespace Backend.Negative
open Backend.Extra

/-- Flip each bit of the two fixed zero fields in BR and BLR for every
source register. These checks include the X30 alias and XZR. -/
theorem branch_fields :
    ((List.range 32).all fun n =>
      [Generated.br, Generated.blr].all fun branch =>
        ((List.range 5) ++ (List.range 6).map (· + 10)).all fun bit =>
          (parse (branch (BitVec.ofNat 32 n) ^^^ (1#32 <<< bit))).isNone) = true := by
  decide +kernel

/-- ADRP is outside this model. Neither a changed width bit nor an N bit
of zero may select our 64-bit bitfield rules. -/
theorem adjacent_formats :
    ([0x90000009#32, 0xf0ffffe9#32, 0x53401c09#32, 0x13401c09#32,
      0xd3001c09#32, 0x93001c09#32].all fun w => (parse w).isNone) = true := by
  decide +kernel

end Backend.Negative
