-- SPDX-License-Identifier: Apache-2.0
import Backend.Access

/-! Prove the previous decoders miss before applying any new rule.
The top byte suffices except for 0x9a, shared with variable shifts. -/
namespace Backend.Dispatch
open A64 Backend.Access

private theorem field_bits {n : Nat} (w : BitVec n) (hi lo : Nat) :
    field w.toNat hi lo = (w.extractLsb' lo (hi - lo + 1)).toNat := by
  rw [field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem numeric (w : BitVec 32) (lo n : Nat) :
    (w.extractLsb' lo n).toNat = (w.toNat >>> lo) % 2^n := rfl

def Header (w : BitVec 32) : Prop :=
  let b := (w.extractLsb' 24 8).toNat
  (b = 0x34 ∨ b = 0x35 ∨ b = 0x38 ∨ b = 0x39 ∨ b = 0x78 ∨ b = 0x79 ∨
   b = 0xb8 ∨ b = 0xb9 ∨ b = 0xf8 ∨ b = 0xda ∨ w.extractLsb' 21 11 = 0x4d4)

private theorem num (w : BitVec 32) (h : Header w) :
    let b := w.toNat / 16777216
    b = 52 ∨ b = 53 ∨ b = 56 ∨ b = 57 ∨ b = 120 ∨ b = 121 ∨
    b = 184 ∨ b = 185 ∨ b = 248 ∨ b = 218 ∨ w.toNat / 2097152 = 1236 := by
  unfold Header at h
  simp only [BitVec.toNat_eq, numeric, Nat.shiftRight_eq_div_pow,
    show (0x4d4 : BitVec 11).toNat = 1236 from rfl] at h
  dsimp only
  omega

set_option maxHeartbeats 1200000 in
theorem miss (w : BitVec 32) (h : Header w) : Miss w := by
  have bound := num w h
  have h0 : ((w.extractLsb' 26 6).toNat == 5) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h1 : ((w.extractLsb' 26 6).toNat == 37) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((w.extractLsb' 24 5).toNat == 17) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h3 : ((w.extractLsb' 24 5).toNat == 11) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h4 : ((w.extractLsb' 24 5).toNat == 10) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h5 : ((w.extractLsb' 24 8).toNat == 84) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h6 : ((w.extractLsb' 25 6).toNat == 27) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h7 : ((w.extractLsb' 25 7).toNat == 90) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h8 : ((w.extractLsb' 23 6).toNat == 36) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h9 : ((w.extractLsb' 25 7).toNat == 84) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h10 : ((w.extractLsb' 23 6).toNat == 37) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h11 : ((w.extractLsb' 16 16).toNat == 54879) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h12 : ((w.extractLsb' 24 5) == (16 : BitVec 5)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((16 : BitVec 5)).toNat = 16 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h13 : ((w.extractLsb' 22 10) == (845 : BitVec 10)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((845 : BitVec 10)).toNat = 845 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h14 : ((w.extractLsb' 22 10) == (589 : BitVec 10)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((589 : BitVec 10)).toNat = 589 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h15 : ((w.extractLsb' 21 11) == (1238 : BitVec 11)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((1238 : BitVec 11)).toNat = 1238 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h16 : ((w.extractLsb' 21 11) == (1240 : BitVec 11)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((1240 : BitVec 11)).toNat = 1240 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h17 : ((w.extractLsb' 16 16) == (54815 : BitVec 16)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((54815 : BitVec 16)).toNat = 54815 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h18 : ((w.extractLsb' 16 16) == (54847 : BitVec 16)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((54847 : BitVec 16)).toNat = 54847 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have h19 : ((w.extractLsb' 23 9) == (293 : BitVec 9)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rw [ne_eq, BitVec.toNat_eq, show ((293 : BitVec 9)).toNat = 293 from rfl]
    rw [numeric, Nat.shiftRight_eq_div_pow]; omega
  have last : ((w.extractLsb' 26 6).toNat == 62 && (w.extractLsb' 24 6).toNat == 57) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, numeric,
      Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨?_, beq_eq_false_iff_ne.mp h19, ?_⟩
  · simp only [decode, field_bits, last, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]
  · simp only [Extra.parse, h12, h13, h14, h15, h16, h17, h18, Bool.and_false, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, if_false, ite_self]

end Backend.Dispatch
