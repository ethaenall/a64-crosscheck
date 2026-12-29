-- SPDX-License-Identifier: Apache-2.0
import Backend.Extra
import Backend.Shift

/-! Relate the two bitfield formats to Rattle's immediate shifts and
extensions. The zero shift and 64-bit extension use the old MOV decoder. -/
namespace Backend.Bitfields
open A64 Backend.Bridge Backend.Extra

theorem step_ubfm (s : State) (d n r last : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.ubfm64 d n r last)) :
    Extra.step s = some (writeReg (nextPc s) (reg d)
      (bitfield false (readReg s (reg n)) (r.toNat % 64) (last.toNat % 64))) :=
  fetched (decode_ubfm d n r last) h

theorem step_sbfm (s : State) (d n r last : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.sbfm64 d n r last)) :
    Extra.step s = some (writeReg (nextPc s) (reg d)
      (bitfield true (readReg s (reg n)) (r.toNat % 64) (last.toNat % 64))) :=
  fetched (decode_sbfm d n r last) h

private theorem move (s : State) (d n : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.mov_reg d n)) :
    Extra.step s = some (writeReg (nextPc s) (reg d) (readReg s (reg n))) := by
  apply step_of_shared
  simp only [A64.step, h, decode_mov_reg, exec, show readReg s 31 = 0 from rfl,
    BitVec.shiftLeft_zero]
  rw [show (0 : Word) ||| readReg s (reg n) = readReg s (reg n) from BitVec.zero_or]

theorem left (x : Word) (k : Nat) (pos : 0 < k) (lt : k < 64) :
    bitfield false x (64 - k) (63 - k) = x <<< k := by
  simp only [bitfield, if_neg (show ¬64 - k ≤ 63 - k by omega), Bool.false_eq_true,
    if_false, show 64 - (64 - k) = k by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < k
  · simp [BitVec.getLsbD_shiftLeft, h]
  · have bound : i - k < 63 - k + 1 := by omega
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      decide_eq_true bound, decide_eq_true (show i - k < 64 by omega), Bool.true_and]

theorem step_lsl (s : State) (d n k : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.lsl_imm d n k)) :
    Extra.step s = some (writeReg (nextPc s) (reg d) (readReg s (reg n) <<< (k.toNat % 64))) := by
  rw [Shift.checked] at h
  split at h
  next zero =>
    rw [zero, BitVec.shiftLeft_zero]
    exact move s d n h
  next nz =>
    rw [step_ubfm s d n _ _ h, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 64 - k.toNat % 64 < 2^32 by omega),
      Nat.mod_eq_of_lt (show 63 - k.toNat % 64 < 2^32 by omega),
      Nat.mod_eq_of_lt (show 64 - k.toNat % 64 < 64 by omega),
      Nat.mod_eq_of_lt (show 63 - k.toNat % 64 < 64 by omega),
      left _ _ (by omega) (by omega)]

theorem right (signed : Bool) (x : Word) (k : Nat) (lt : k < 64) :
    bitfield signed x k 63 = if signed then x.sshiftRight k else x >>> k := by
  simp only [bitfield, if_pos (show k ≤ 63 by omega)]
  cases signed <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · change (((x >>> k).setWidth (64 - k)).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    by_cases h : i < 64 - k
    · rw [decide_eq_true h, Bool.true_and]; rfl
    · have zero : x.getLsbD (k + i) = false := by
        apply Bool.eq_false_iff.mpr
        intro h'
        have := BitVec.lt_of_getLsbD h'
        omega
      change _ = (x >>> k).getLsbD i
      simp only [BitVec.getLsbD_ushiftRight, zero, Bool.and_false]
  · change (((x >>> k).setWidth (64 - k)).signExtend 64).getLsbD i =
      (x.sshiftRight k).getLsbD i
    rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, decide_eq_true hi,
      decide_eq_false (Nat.not_le_of_lt hi), Bool.not_false, Bool.true_and, Bool.true_and]
    simp only [show i < 64 - k ↔ k + i < 64 by omega]
    split
    · rw [BitVec.getLsbD_setWidth, decide_eq_true (show i < 64 - k by omega), Bool.true_and,
        BitVec.getLsbD_ushiftRight]
    · rw [BitVec.msb_setWidth, decide_eq_true (show 0 < 64 - k by omega), Bool.true_and,
        BitVec.getLsbD_ushiftRight, show k + (64 - k - 1) = 63 by omega]
      rfl

theorem step_right (s : State) (signed : Bool) (d n k : BitVec 32)
    (h : s.code s.pc.toNat =
      some (if signed then Generated.asr_imm d n k else Generated.lsr_imm d n k)) :
    let x := readReg s (reg n)
    Extra.step s = some (writeReg (nextPc s) (reg d)
      (if signed then x.sshiftRight (k.toNat % 64) else x >>> (k.toNat % 64))) := by
  have count : (k &&& 63#32).toNat % 64 = k.toNat % 64 := by
    rw [(Shift.count k).1, Nat.mod_mod]
  cases signed
  · rw [step_ubfm s d n (k &&& 63#32) 63 h, count]
    exact congrArg (fun v => some (writeReg (nextPc s) (reg d) v))
      (right false _ _ (Nat.mod_lt k.toNat (by decide)))
  · rw [step_sbfm s d n (k &&& 63#32) 63 h, count]
    exact congrArg (fun v => some (writeReg (nextPc s) (reg d) v))
      (right true _ _ (Nat.mod_lt k.toNat (by decide)))

theorem step_extend (s : State) (signed : Bool) (w : BitVec 2) (d n : BitVec 32)
    (h : s.code s.pc.toNat =
      some (if signed then Generated.sxt w d n else Generated.uxt w d n)) :
    let x := readReg s (reg n)
    let low := x.setWidth (8 * 2^w.toNat)
    Extra.step s = some (writeReg (nextPc s) (reg d)
      (if signed then low.signExtend 64 else low.setWidth 64)) := by
  have widths : ∀ a : BitVec 2, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have narrow (last : BitVec 32) (word : s.code s.pc.toNat =
      some (if signed then Generated.sbfm64 d n 0 last else Generated.ubfm64 d n 0 last)) :
      let v := (readReg s (reg n)).setWidth (last.toNat % 64 + 1)
      Extra.step s = some (writeReg (nextPc s) (reg d)
        (if signed then v.signExtend 64 else v.setWidth 64)) := by
    cases signed
    · rw [step_ubfm s d n 0 last word]
      simp [bitfield]
    · rw [step_sbfm s d n 0 last word]
      simp [bitfield]
  rcases widths w with rfl | rfl | rfl | rfl
  · exact narrow 7 (by cases signed <;> exact h)
  · exact narrow 15 (by cases signed <;> exact h)
  · exact narrow 31 (by cases signed <;> exact h)
  · have mov := move s d n (by cases signed <;> exact h)
    change Extra.step s = some (writeReg (nextPc s) (reg d)
      (if signed then ((readReg s (reg n)).setWidth 64).signExtend 64
       else ((readReg s (reg n)).setWidth 64).setWidth 64))
    simpa only [BitVec.setWidth_eq, BitVec.signExtend_eq, ite_self] using mov

end Backend.Bitfields
