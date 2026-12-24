-- SPDX-License-Identifier: Apache-2.0
import Backend.Layout
import Backend.RoundTrip

/-! Decoder correctness for the lifted Rattle encoders. The format theorems
show what the CPU instruction fields contain. Apply the model's decoder to
those fields to recover the intended instruction, including the aliases.
Register and immediate arguments are masked just as in Rattle. -/
namespace Backend.Bridge
open A64

/-- Only the low five bits of a register argument enter an instruction. -/
abbrev reg (r : BitVec 32) : Fin 32 := (r.setWidth 5).toFin

theorem decode_add_reg (rd rn rm : BitVec 32) :
    decode (Generated.add_reg rd rn rm) = some (.addReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.add_reg]
  exact RoundTrip.add_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_sub_reg (rd rn rm : BitVec 32) :
    decode (Generated.sub_reg rd rn rm) = some (.subReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.sub_reg]
  exact RoundTrip.sub_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_adds_reg (rd rn rm : BitVec 32) :
    decode (Generated.adds_reg rd rn rm) = some (.addsReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.adds_reg]
  exact RoundTrip.adds_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_subs_reg (rd rn rm : BitVec 32) :
    decode (Generated.subs_reg rd rn rm) = some (.subsReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.subs_reg]
  exact RoundTrip.subs_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_and_reg (rd rn rm : BitVec 32) :
    decode (Generated.and_reg rd rn rm) = some (.andReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.and_reg]
  exact RoundTrip.and_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_orr_reg (rd rn rm : BitVec 32) :
    decode (Generated.orr_reg rd rn rm) = some (.orrReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.orr_reg]
  exact RoundTrip.orr_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_eor_reg (rd rn rm : BitVec 32) :
    decode (Generated.eor_reg rd rn rm) = some (.eorReg (reg rd) (reg rn) (reg rm) 0) := by
  rw [Layout.eor_reg]
  exact RoundTrip.eor_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_add_sp_reg (rd rn rm : BitVec 32) :
    decode (Generated.add_sp_reg rd rn rm) = some (.addExt (reg rd) (reg rn) (reg rm) 3 0) := by
  rw [Layout.add_sp_reg]
  exact RoundTrip.add_sp_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_sub_sp_reg (rd rn rm : BitVec 32) :
    decode (Generated.sub_sp_reg rd rn rm) = some (.subExt (reg rd) (reg rn) (reg rm) 3 0) := by
  rw [Layout.sub_sp_reg]
  exact RoundTrip.sub_sp_reg (rd.setWidth 5) (rn.setWidth 5) (rm.setWidth 5)

theorem decode_add_imm (rd rn imm : BitVec 32) :
    decode (Generated.add_imm rd rn imm) = some (.addImm (reg rd) (reg rn) (imm.setWidth 12).toNat) := by
  rw [Layout.add_imm]
  exact RoundTrip.add_imm (rd.setWidth 5) (rn.setWidth 5) (imm.setWidth 12)

theorem decode_sub_imm (rd rn imm : BitVec 32) :
    decode (Generated.sub_imm rd rn imm) = some (.subImm (reg rd) (reg rn) (imm.setWidth 12).toNat) := by
  rw [Layout.sub_imm]
  exact RoundTrip.sub_imm (rd.setWidth 5) (rn.setWidth 5) (imm.setWidth 12)

theorem decode_adds_imm (rd rn imm : BitVec 32) :
    decode (Generated.adds_imm rd rn imm) = some (.addsImm (reg rd) (reg rn) (imm.setWidth 12).toNat) := by
  rw [Layout.adds_imm]
  exact RoundTrip.adds_imm (rd.setWidth 5) (rn.setWidth 5) (imm.setWidth 12)

theorem decode_subs_imm (rd rn imm : BitVec 32) :
    decode (Generated.subs_imm rd rn imm) = some (.subsImm (reg rd) (reg rn) (imm.setWidth 12).toNat) := by
  rw [Layout.subs_imm]
  exact RoundTrip.subs_imm (rd.setWidth 5) (rn.setWidth 5) (imm.setWidth 12)

theorem decode_movz (rd imm16 hw : BitVec 32) :
    decode (Generated.movz rd imm16 hw) =
      some (.movZ (reg rd) (imm16.setWidth 16).toNat (hw.setWidth 2).toFin) := by
  rw [Layout.movz]
  exact RoundTrip.movz (rd.setWidth 5) (imm16.setWidth 16) (hw.setWidth 2)

theorem decode_movk (rd imm16 hw : BitVec 32) :
    decode (Generated.movk rd imm16 hw) =
      some (.movK (reg rd) (imm16.setWidth 16).toNat (hw.setWidth 2).toFin) := by
  rw [Layout.movk]
  exact RoundTrip.movk (rd.setWidth 5) (imm16.setWidth 16) (hw.setWidth 2)

-- Each alias inherits the semantics of an instruction above.
theorem decode_mov_reg (rd rm : BitVec 32) :
    decode (Generated.mov_reg rd rm) = some (.orrReg (reg rd) 31 (reg rm) 0) := by
  rw [Layout.mov_reg]
  exact RoundTrip.orr_reg (rd.setWidth 5) 31 (rm.setWidth 5)

theorem decode_mov_sp (rd rn : BitVec 32) :
    decode (Generated.mov_sp rd rn) = some (.addImm (reg rd) (reg rn) 0) :=
  decode_add_imm rd rn 0

theorem decode_cmp_imm (rn imm : BitVec 32) :
    decode (Generated.cmp_imm rn imm) = some (.subsImm 31 (reg rn) (imm.setWidth 12).toNat) :=
  decode_subs_imm 31 rn imm

theorem decode_cmn_imm (rn imm : BitVec 32) :
    decode (Generated.cmn_imm rn imm) = some (.addsImm 31 (reg rn) (imm.setWidth 12).toNat) :=
  decode_adds_imm 31 rn imm

theorem decode_cmp_reg (rn rm : BitVec 32) :
    decode (Generated.cmp_reg rn rm) = some (.subsReg 31 (reg rn) (reg rm) 0) :=
  decode_subs_reg 31 rn rm

theorem decode_neg_reg (rd rm : BitVec 32) :
    decode (Generated.neg_reg rd rm) = some (.subReg (reg rd) 31 (reg rm) 0) :=
  decode_sub_reg rd 31 rm

-- Narrow extension and nonzero immediate shifts need an unmodeled bitfield
-- instruction. Only the MOV cases have a decoder theorem here.
theorem decode_uxt (rd rn : BitVec 32) :
    decode (Generated.uxt 3 rd rn) = some (.orrReg (reg rd) 31 (reg rn) 0) :=
  decode_mov_reg rd rn

theorem decode_sxt (rd rn : BitVec 32) :
    decode (Generated.sxt 3 rd rn) = some (.orrReg (reg rd) 31 (reg rn) 0) :=
  decode_mov_reg rd rn

theorem decode_lsl_imm (rd rn k : BitVec 32) (zero : k &&& 63#32 = 0#32) :
    decode (Generated.lsl_imm rd rn k) = some (.orrReg (reg rd) 31 (reg rn) 0) := by
  simp only [Generated.lsl_imm, zero, if_true]
  exact decode_mov_reg rd rn

-- Only the 64-bit width is in scope for single-register loads and stores.
theorem decode_ldr_uoff (rt rn scaled : BitVec 32) :
    decode (Generated.ldr_uoff 3 rt rn scaled) =
      some (.ldr (reg rt) (reg rn) (scaled.setWidth 12).toNat) := by
  rw [Layout.ldr_uoff]
  exact RoundTrip.ldr_uoff (rt.setWidth 5) (rn.setWidth 5) (scaled.setWidth 12)

theorem decode_str_uoff (rt rn scaled : BitVec 32) :
    decode (Generated.str_uoff 3 rt rn scaled) =
      some (.str (reg rt) (reg rn) (scaled.setWidth 12).toNat) := by
  rw [Layout.str_uoff]
  exact RoundTrip.str_uoff (rt.setWidth 5) (rn.setWidth 5) (scaled.setWidth 12)

/-- A pair with writeback cannot overwrite either transferred register.
Encoding 31 in the base field denotes SP rather than a GPR. -/
def SafeBase (rt rt2 rn : BitVec 32) : Prop :=
  (reg rn).val = 31 ∨ (reg rt ≠ reg rn ∧ reg rt2 ≠ reg rn)

theorem decode_stp_off (rt rt2 rn : BitVec 32) (off : BitVec 64) :
    decode (Generated.stp_off rt rt2 rn off) =
      some (.stp (reg rt) (reg rt2) (reg rn) 2 (off.setWidth 7).toNat) := by
  rw [Layout.stp_off]
  exact RoundTrip.stp_off (rt.setWidth 5) (rt2.setWidth 5) (rn.setWidth 5) (off.setWidth 7)

theorem decode_ldp_off (rt rt2 rn : BitVec 32) (off : BitVec 64)
    (diff : reg rt ≠ reg rt2) :
    decode (Generated.ldp_off rt rt2 rn off) =
      some (.ldp (reg rt) (reg rt2) (reg rn) 2 (off.setWidth 7).toNat) := by
  rw [Layout.ldp_off]
  exact RoundTrip.ldp_off (rt.setWidth 5) (rt2.setWidth 5) (rn.setWidth 5) (off.setWidth 7) diff

theorem decode_stp_pre (rt rt2 rn : BitVec 32) (off : BitVec 64)
    (safe : SafeBase rt rt2 rn) :
    decode (Generated.stp_pre rt rt2 rn off) =
      some (.stp (reg rt) (reg rt2) (reg rn) 3 (off.setWidth 7).toNat) := by
  rw [Layout.stp_pre]
  exact RoundTrip.stp_pre (rt.setWidth 5) (rt2.setWidth 5) (rn.setWidth 5) (off.setWidth 7) safe

theorem decode_ldp_post (rt rt2 rn : BitVec 32) (off : BitVec 64)
    (safe : SafeBase rt rt2 rn) (diff : reg rt ≠ reg rt2) :
    decode (Generated.ldp_post rt rt2 rn off) =
      some (.ldp (reg rt) (reg rt2) (reg rn) 1 (off.setWidth 7).toNat) := by
  rw [Layout.ldp_post]
  exact RoundTrip.ldp_post (rt.setWidth 5) (rt2.setWidth 5) (rn.setWidth 5) (off.setWidth 7) safe diff

-- Branch words are in four-byte units. Sign extension occurs at execution.
theorem decode_b_rel (words : BitVec 64) :
    decode (Generated.b_rel words) = some (.b (words.setWidth 26).toNat) := by
  rw [Layout.b_rel]
  exact RoundTrip.b_rel (words.setWidth 26)

theorem decode_bl_rel (words : BitVec 64) :
    decode (Generated.bl_rel words) = some (.bl (words.setWidth 26).toNat) := by
  rw [Layout.bl_rel]
  exact RoundTrip.bl_rel (words.setWidth 26)

theorem decode_b_cond (c : BitVec 4) (words : BitVec 64) :
    decode (Generated.b_cond c words) = some (.bCond c.toFin (words.setWidth 19).toNat) := by
  rw [Layout.b_cond]
  exact RoundTrip.b_cond c (words.setWidth 19)

theorem decode_cbz (rt : BitVec 32) (words : BitVec 64) :
    decode (Generated.cbz rt words) = some (.cbz (reg rt) (words.setWidth 19).toNat) := by
  rw [Layout.cbz]
  exact RoundTrip.cbz (rt.setWidth 5) (words.setWidth 19)

theorem decode_cbnz (rt : BitVec 32) (words : BitVec 64) :
    decode (Generated.cbnz rt words) = some (.cbnz (reg rt) (words.setWidth 19).toNat) := by
  rw [Layout.cbnz]
  exact RoundTrip.cbnz (rt.setWidth 5) (words.setWidth 19)

theorem decode_RET : decode Generated.RET = some (.ret 30) := RoundTrip.ret

end Backend.Bridge
