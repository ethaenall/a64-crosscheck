-- SPDX-License-Identifier: Apache-2.0
import Backend.Generated

/-! The original cast of a signed i64 to u32 can fail in strict MIR.
The bit-vector expression Generated.mask_signed specifies truncating
machine behavior only. Prove that applying the mask before converting
both avoids loss and computes exactly that word for every width. -/
namespace Backend.Signed

def mask (width : BitVec 32) :=
  if width ≥ 32 then 0xffffffff#32 else (1#32 <<< width.toNat) - 1

def wide (width : BitVec 32) (v : BitVec 64) := v &&& (mask width).setWidth 64

theorem fits (width : BitVec 32) (v : BitVec 64) :
    0 ≤ (wide width v).toInt ∧ (wide width v).toInt < 2^32 := by
  have bound : (wide width v).toNat < 2^32 := by
    rw [wide, BitVec.toNat_and]
    apply Nat.lt_of_le_of_lt Nat.and_le_right
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact (mask width).isLt
  unfold BitVec.toInt
  split <;> omega

theorem corrected (width : BitVec 32) (v : BitVec 64) :
    (wide width v).setWidth 32 = Generated.mask_signed width v := by
  rw [wide, BitVec.setWidth_and, BitVec.setWidth_setWidth (by decide)]
  rfl

private theorem mask_value (width : BitVec 32) :
    (mask width).toNat = 2 ^ min width.toNat 32 - 1 := by
  unfold mask
  split
  next big =>
    have b : 32 ≤ width.toNat := big
    rw [Nat.min_eq_right b]; rfl
  next small =>
    have b : width.toNat < 32 := Nat.lt_of_not_ge small
    have pos : 0 < 2 ^ width.toNat := Nat.two_pow_pos _
    have fit : 2 ^ width.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) b
    rw [Nat.min_eq_left (Nat.le_of_lt b), BitVec.toNat_sub, BitVec.toNat_shiftLeft,
        show (1#32).toNat = 1 from rfl, show (1 : BitVec 32).toNat = 1 from rfl,
        Nat.one_shiftLeft, Nat.mod_eq_of_lt fit]
    omega

/-- Negative values use the low bits of their two's-complement representation. -/
theorem field (width : BitVec 32) (v : BitVec 64) :
    (wide width v).toNat = v.toNat % 2 ^ min width.toNat 32 := by
  rw [wide, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide),
      mask_value, Nat.and_two_pow_sub_one_eq_mod]

end Backend.Signed
