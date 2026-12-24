-- SPDX-License-Identifier: Apache-2.0
import Compiled.Linked
import Backend.Direct
import Backend.Offset

/-! Reconstruct the linked words from the lifted encoders.
The instruction selection here is a transcript, not a formalization of MIR
lowering. Displacements are in instructions, including negative offsets. -/
namespace Backend.Linked
open A64 Generated

def mainImage : Array (BitVec 32) := #[
  sub_imm 9 31 192, cmp_reg 9 28, b_cond 2 2, b_rel 168,
  stp_pre 29 30 31 (-2), mov_sp 29 31, sub_imm 31 31 176, stp_off 19 20 29 (-3),
  movz 0 19 0, movz 1 61 0, bl_rel 471, movz 1 42 0,
  cmp_reg 0 1, b_cond 1 4, movz 9 42 0, mov_reg 19 9,
  b_rel 3, movz 9 1 0, mov_reg 19 9, mov_reg 0 19,
  ldp_off 19 20 29 (-3), mov_sp 31 29, ldp_post 29 30 31 2, RET]

def distanceImage : Array (BitVec 32) := #[
  sub_imm 9 31 192, cmp_reg 9 28, b_cond 2 2, b_rel (-313),
  stp_pre 29 30 31 (-2), mov_sp 29 31, sub_imm 31 31 176, stp_off 19 20 29 (-3),
  stp_off 21 22 29 (-5), mov_reg 19 0, mov_reg 20 1, cmp_reg 0 1,
  b_cond 2 5, mov_reg 1 19, sub_reg 0 20 19, mov_reg 21 0,
  b_rel 4, mov_reg 1 20, sub_reg 0 19 20, mov_reg 21 0,
  mov_reg 0 21, ldp_off 19 20 29 (-3), ldp_off 21 22 29 (-5), mov_sp 31 29,
  ldp_post 29 30 31 2, RET]

theorem exact_words :
    mainImage = Compiled.mainWords ∧ distanceImage = Compiled.fnWords := by
  decide +kernel

/-- Derive the actual forward call and both overflow-guard branches from
the linked addresses. The handler itself is outside this code image. -/
theorem fixups :
    Direct.fixup true (Direct.site Compiled.mainPC 0 10) Compiled.fnPC =
      Compiled.mainWords[10]? ∧
    Direct.fixup false (Direct.site Compiled.mainPC 0 3) 0x10000c2ac =
      Compiled.mainWords[3]? ∧
    Direct.fixup false (Direct.site Compiled.fnPC 0 3) 0x10000c2ac =
      Compiled.fnWords[3]? := by
  decide +kernel

/-- The closest invalid aligned targets on both sides, both valid extremes,
an unaligned target and a branch across the address-space boundary. -/
theorem branch_limits :
    Direct.fixup false 0x08000000 0 = some 0x16000000 ∧
    Direct.fixup true 0 0x07fffffc = some 0x95ffffff ∧
    Direct.fixup false 0x08000004 0 = none ∧
    Direct.fixup true 0 0x08000000 = none ∧
    Direct.fixup true 4 6 = none ∧
    Direct.fixup false 0 0xfffffffffffffffc = some 0x17ffffff := by
  decide +kernel

/-- The limit applies to the wrapped sum. A carry past bit 63 can therefore
produce a small offset. The no_wrap lemma states the extra hypothesis. -/
theorem offset_limits :
    Offset.fixup 0 0xffffffff 0 true = some [0xd29fffe0, 0xf2bfffe0, 0x8b000360] ∧
    Offset.fixup 0 0xffffffff 1 false = none ∧
    Offset.fixup 0 0xffffffffffffffff 4 false = some [0xd2800060, 0xf2a00000] := by
  decide +kernel

def entry (x y : Word) : State :=
  { (Compiled.withArgs x y) with
    code := fun a =>
      if a < Compiled.fnPC.toNat then Mixed.imageAt Compiled.mainPC.toNat mainImage a
      else Mixed.imageAt Compiled.fnPC.toNat distanceImage a }

/-- Every argument pair at the call site, in the reconstructed image. -/
theorem distance (x y : Word) :
    ∃ t, Mixed.Finishes (if x.toNat < y.toNat then 22 else 21) (entry x y) t ∧
      Compiled.Returns (entry x y) t ∧ t.pc = Compiled.mainPC + 44 ∧
      (t.regs 0).toNat = (x.toNat - y.toNat) + (y.toNat - x.toNat) := by
  have same : entry x y = Compiled.withArgs x y := by
    unfold entry
    rw [exact_words.1, exact_words.2]
    rfl
  rw [same]
  exact Compiled.linked_correct x y

end Backend.Linked
