-- SPDX-License-Identifier: Apache-2.0
import Backend.Branches

namespace Backend.TestBranch
open A64 Backend.RoundTrip

def Fits14 (words : Word) : Prop := -8192 ≤ words.toInt ∧ words.toInt < 8192

theorem target14 (pc words : Word) (fit : Fits14 words) :
    branchTarget14 pc (words.setWidth 14).toNat = pc + words * 4 := by
  unfold branchTarget14
  apply congrArg (pc + ·)
  apply congrArg (· * (4 : Word))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  unfold Fits14 BitVec.toInt at fit
  split
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

/-- b5 = 0 selects Wt. Only low 32 bits can affect that outcome. -/
theorem width (x : Word) (bit : Fin 64) :
    (if bit.val < 32 then (x.setWidth 32).getLsbD bit.val else x.getLsbD bit.val) =
      x.getLsbD bit.val := by
  split
  · simp [*]
  · rfl

theorem step_testBit (s : State) (nz : Bool) (rt : BitVec 5) (bit : Fin 64)
    (words : Word) (fit : Fits14 words)
    (fetch : s.code s.pc.toNat = some (testBit nz rt bit words)) :
    step s = some {s with pc := if (readReg s rt.toFin).getLsbD bit.val = nz
      then s.pc + words * 4 else s.pc + 4} := by
  cases nz <;> simp only [step, fetch, decode_testBit, Bool.false_eq_true, if_false, if_true,
    exec, target14 _ _ fit, Bool.not_eq_true'] <;> split <;> rfl

/-- First out-of-range positive and negative word displacements alias
the opposite endpoint. This also affects the Test aliases in buf.rt. -/
theorem wrap19 (rt : BitVec 32) (c : BitVec 4) :
    Generated.cbz rt 262144 = Generated.cbz rt (-262144) ∧
    Generated.cbnz rt 262144 = Generated.cbnz rt (-262144) ∧
    Generated.b_cond c 262144 = Generated.b_cond c (-262144) ∧
    Generated.cbz rt (-262145) = Generated.cbz rt 262143 ∧
    Generated.cbnz rt (-262145) = Generated.cbnz rt 262143 ∧
    Generated.b_cond c (-262145) = Generated.b_cond c 262143 := by
  simp +ground only [Layout.cbz, Layout.cbnz, Layout.b_cond, and_true]

theorem wrong_target (s : State) (fetch : s.code s.pc.toNat = some (Generated.cbz 31 262144)) :
    step s = some {s with pc := s.pc - 1048576} ∧ s.pc - 1048576 ≠ s.pc + 1048576 := by
  rw [(wrap19 31 0).1] at fetch
  rw [Branches.step_cbz s 31 (-262144) (by unfold Branches.Fits19; decide) fetch,
    if_pos (show readReg s (Bridge.reg 31) = 0 from rfl)]
  constructor
  · rw [BitVec.sub_eq_add_neg, show (-262144 : Word) * 4 = -1048576 from by decide]
  · intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, show (1048576 : Word).toNat = 1048576 from rfl] at h
    omega

end Backend.TestBranch
