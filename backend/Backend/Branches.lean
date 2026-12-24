-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge

/-! The encoder masks a displacement measured in words. The model sign
extends the immediate and multiplies it by four relative to the current
instruction. The signed range is essential to recover the original argument.
All additions to the PC are modulo 2^64, as in the two models. -/
namespace Backend.Branches
open A64 Backend.Bridge

def Fits26 (words : Word) : Prop := -(2^25) ≤ words.toInt ∧ words.toInt < 2^25
def Fits19 (words : Word) : Prop := -(2^18) ≤ words.toInt ∧ words.toInt < 2^18

theorem target26 (pc words : Word) (fit : Fits26 words) :
    branchTarget pc (words.setWidth 26).toNat = pc + words * 4 := by
  unfold branchTarget
  apply congrArg (pc + ·)
  apply congrArg (· * (4 : Word))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  unfold Fits26 BitVec.toInt at fit
  split
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

theorem target19 (pc words : Word) (fit : Fits19 words) :
    branchTarget19 pc (words.setWidth 19).toNat = pc + words * 4 := by
  unfold branchTarget19
  apply congrArg (pc + ·)
  apply congrArg (· * (4 : Word))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  unfold Fits19 BitVec.toInt at fit
  split
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

/-- Rattle's 14 conditions are paired opposites on every NZCV input. -/
theorem invert_cond (f : Flags) (c : BitVec 4) (valid : c.toNat < 14) :
    condHolds f (Generated.invert c).toFin = !(condHolds f c.toFin) := by
  have all : ∀ (n z k v : Bool) (d : BitVec 4), d.toNat < 14 →
      condHolds ⟨n, z, k, v⟩ (Generated.invert d).toFin =
        !(condHolds ⟨n, z, k, v⟩ d.toFin) := by decide +kernel
  exact all f.n f.z f.c f.v c valid

theorem step_b_rel (s : State) (words : Word) (fit : Fits26 words)
    (word : s.code s.pc.toNat = some (Generated.b_rel words)) :
    step s = some { s with pc := s.pc + words * 4 } := by
  simp only [step, word, decode_b_rel, exec, target26 _ _ fit]

theorem step_bl_rel (s : State) (words : Word) (fit : Fits26 words)
    (word : s.code s.pc.toNat = some (Generated.bl_rel words)) :
    step s = some { s with
      pc := s.pc + words * 4
      regs := fun i => if i = 30 then s.pc + 4 else s.regs i } := by
  simp only [step, word, decode_bl_rel, exec, target26 _ _ fit]
  rfl

theorem step_b_cond (s : State) (c : BitVec 4) (words : Word) (fit : Fits19 words)
    (word : s.code s.pc.toNat = some (Generated.b_cond c words)) :
    step s = some { s with pc := if condHolds s.flags c.toFin
                                then s.pc + words * 4 else s.pc + 4 } := by
  simp only [step, word, decode_b_cond, exec, target19 _ _ fit]
  split <;> rfl

theorem step_cbz (s : State) (rt : BitVec 32) (words : Word) (fit : Fits19 words)
    (word : s.code s.pc.toNat = some (Generated.cbz rt words)) :
    step s = some { s with pc := if readReg s (reg rt) = 0
                                then s.pc + words * 4 else s.pc + 4 } := by
  simp only [step, word, decode_cbz, exec, target19 _ _ fit, beq_iff_eq]
  split <;> rfl

theorem step_cbnz (s : State) (rt : BitVec 32) (words : Word) (fit : Fits19 words)
    (word : s.code s.pc.toNat = some (Generated.cbnz rt words)) :
    step s = some { s with pc := if readReg s (reg rt) ≠ 0
                                then s.pc + words * 4 else s.pc + 4 } := by
  simp only [step, word, decode_cbnz, exec, target19 _ _ fit, bne_iff_ne]
  split <;> rfl

end Backend.Branches
