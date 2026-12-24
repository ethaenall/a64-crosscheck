-- SPDX-License-Identifier: Apache-2.0
import Backend.Branches

/-! Direct B/BL fixups from lib.rt after successful offset lookup. Arithmetic
uses the linker's 64-bit wrapping offsets. Reading the wrapped difference as
signed models a two's-complement reinterpretation. This does not assert that a
strict MIR cast succeeds, that a slot exists, or that the word was installed.
Execution below assumes the installed word at the relocated PC. -/
namespace Backend.Direct
open A64 Backend.Branches

/-- textStart and emitted are byte offsets, index counts words in this item. -/
def site (textStart emitted index : Word) : Word := textStart + emitted + index * 4

/-- The arithmetic guard in the linker, before the buffer lookup. -/
def fixup (link : Bool) (pc target : Word) : Option (BitVec 32) :=
  let delta := target - pc
  if delta.toInt < -0x08000000 ∨ delta.toInt ≥ 0x08000000 ∨ (delta &&& 3) ≠ 0 then
    none
  else
    let words := delta.sshiftRight 2
    some (if link then Generated.bl_rel words else Generated.b_rel words)

private theorem low_bits (d : Word) : (d &&& 3) = 0 ↔ d.toInt % 4 = 0 := by
  have h : (d &&& 3).toNat = d.toNat % 4 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod d.toNat 2
  unfold BitVec.toInt
  constructor
  · intro eq
    rw [eq, show (0 : Word).toNat = 0 from rfl] at h
    split <;> omega
  · intro eq
    apply BitVec.eq_of_toNat_eq
    rw [show (0 : Word).toNat = 0 from rfl]
    split at eq <;> omega

/-- Includes the negative endpoint and excludes the positive endpoint.
Only the displacement, not the absolute address, is checked for alignment. -/
theorem reject_iff (link : Bool) (pc target : Word) :
    fixup link pc target = none ↔
      (target - pc).toInt < -(2^27) ∨ (target - pc).toInt ≥ 2^27 ∨
      (target - pc).toInt % 4 ≠ 0 := by
  simp only [fixup, ne_eq, low_bits]
  split
  · exact iff_of_true rfl (by omega)
  · exact iff_of_false (by simp) (by omega)

/-- The same test on mathematical offsets when their difference fits i64. -/
theorem reject_offsets (link : Bool) (pc target : Word)
    (lo : -(2^63) ≤ (target.toNat : Int) - pc.toNat)
    (hi : (target.toNat : Int) - pc.toNat < 2^63) :
    fixup link pc target = none ↔
      (target.toNat : Int) - pc.toNat < -(2^27) ∨
      (target.toNat : Int) - pc.toNat ≥ 2^27 ∨
      ((target.toNat : Int) - pc.toNat) % 4 ≠ 0 := by
  have delta : (target - pc).toInt = (target.toNat : Int) - pc.toNat := by
    unfold BitVec.toInt
    rw [BitVec.toNat_sub]
    split <;> omega
  rw [reject_iff, delta]

theorem scale (d : Word) (lo : -(2^27) ≤ d.toInt) (hi : d.toInt < 2^27)
    (aligned : (d &&& 3) = 0) :
    Fits26 (d.sshiftRight 2) ∧ (d.sshiftRight 2) * 4 = d := by
  rw [low_bits] at aligned
  have exactScale : (d.sshiftRight 2).toInt * 4 = d.toInt := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    omega
  constructor
  · unfold Fits26
    omega
  · have eq := congrArg (BitVec.ofInt 64) exactScale
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at eq
    exact eq

/-- A successful patch reaches the exact relocated target for every common
image slide. BL saves the relocated return address in X30. B preserves X30. -/
theorem step_direct (s : State) (link : Bool) (slide textStart emitted index target : Word)
    (word : BitVec 32) (pc : s.pc = slide + site textStart emitted index)
    (patch : fixup link (site textStart emitted index) target = some word)
    (loaded : s.code s.pc.toNat = some word) :
    step s = some { s with pc := slide + target
                           regs := fun i => if link ∧ i = 30 then s.pc + 4 else s.regs i } := by
  unfold fixup at patch
  dsimp only at patch
  split at patch
  · contradiction
  next ok =>
    simp only [not_or, ne_eq, Decidable.not_not] at ok
    obtain ⟨fit, displacement⟩ := scale (target - site textStart emitted index)
      (by omega) (by omega) ok.2.2
    have dest : s.pc + (target - site textStart emitted index).sshiftRight 2 * 4 =
        slide + target := by
      rw [displacement, pc, BitVec.add_assoc, BitVec.add_comm (site _ _ _),
          BitVec.sub_add_cancel]
    rw [← Option.some.inj patch] at loaded
    cases link
    · rw [step_b_rel s _ fit loaded, dest]
      simp
    · rw [step_bl_rel s _ fit loaded, dest]
      simp

end Backend.Direct
