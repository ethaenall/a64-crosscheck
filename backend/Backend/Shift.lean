-- SPDX-License-Identifier: Apache-2.0
import Backend.Generated

namespace Backend.Shift
open Generated

/-- Resolve the two wrapping subtractions in lsl_imm to the natural
differences used in the standalone checked-subtraction harness. -/
theorem count (k : BitVec 32) :
    let s := k &&& 63#32
    s.toNat = k.toNat % 64 ∧ s ≤ 63#32 ∧
    (64#32 - s).toNat = 64 - k.toNat % 64 ∧
    (63#32 - s).toNat = 63 - k.toNat % 64 := by
  let s := k &&& 63#32
  have eq : s.toNat = k.toNat % 64 := by
    rw [show s = k &&& 63#32 from rfl, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6
  have h63 : s ≤ 63#32 := by
    rw [BitVec.le_def, eq]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 64))
  have h64 := BitVec.le_trans h63 (by decide : 63#32 ≤ 64#32)
  exact ⟨eq, h63, by rw [BitVec.toNat_sub_of_le h64, eq]; rfl,
                   by rw [BitVec.toNat_sub_of_le h63, eq]; rfl⟩

theorem checked (rd rn k : BitVec 32) :
    lsl_imm rd rn k =
      if k.toNat % 64 = 0 then mov_reg rd rn
      else ubfm64 rd rn (BitVec.ofNat 32 (64 - k.toNat % 64))
                        (BitVec.ofNat 32 (63 - k.toNat % 64)) := by
  obtain ⟨eq, _, a, b⟩ := count k
  simp only [lsl_imm, ← a, ← b, BitVec.ofNat_toNat]
  have h : (k &&& 63#32).toNat = 0 ↔ k &&& 63#32 = 0#32 := by
    exact ⟨fun he => BitVec.eq_of_toNat_eq he, fun he => by rw [he]; rfl⟩
  simp only [← eq, h, BitVec.setWidth_eq]

end Backend.Shift
