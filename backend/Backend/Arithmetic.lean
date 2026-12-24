-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge
import Mixed.Basic
import Mixed.Flags

/-! Straight-line integer code over registers and immediates that fit their fields.
The evaluator uses word arithmetic and mathematical NZCV rules, independently
of instruction decoding. It shares the register access primitives of the model.
-/
namespace Backend.Arithmetic
open A64 Backend.Bridge

abbrev Reg := BitVec 5

inductive Op where
  | add (d n m : Reg)
  | sub (d n m : Reg)
  | adds (d n m : Reg)
  | subs (d n m : Reg)
  | band (d n m : Reg)
  | bor (d n m : Reg)
  | xor (d n m : Reg)
  | addSP (d n m : Reg)
  | subSP (d n m : Reg)
  | addI (d n : Reg) (imm : BitVec 12)
  | subI (d n : Reg) (imm : BitVec 12)
  | addsI (d n : Reg) (imm : BitVec 12)
  | subsI (d n : Reg) (imm : BitVec 12)
  | cmpI (n : Reg) (imm : BitVec 12)
  | cmnI (n : Reg) (imm : BitVec 12)
  | mov (d n : Reg)
  | movSP (d n : Reg)
  | neg (d n : Reg)
  | cmp (d n : Reg)
  | movZ (d : Reg) (imm : BitVec 16) (hw : BitVec 2)
  | movK (d : Reg) (imm : BitVec 16) (hw : BitVec 2)

private abbrev arg {n : Nat} (x : BitVec n) := x.setWidth 32

/-- Lower each operation through the corresponding Rattle encoder. -/
def emit : Op → BitVec 32
  | .add d n m => Generated.add_reg (arg d) (arg n) (arg m)
  | .sub d n m => Generated.sub_reg (arg d) (arg n) (arg m)
  | .adds d n m => Generated.adds_reg (arg d) (arg n) (arg m)
  | .subs d n m => Generated.subs_reg (arg d) (arg n) (arg m)
  | .band d n m => Generated.and_reg (arg d) (arg n) (arg m)
  | .bor d n m => Generated.orr_reg (arg d) (arg n) (arg m)
  | .xor d n m => Generated.eor_reg (arg d) (arg n) (arg m)
  | .addSP d n m => Generated.add_sp_reg (arg d) (arg n) (arg m)
  | .subSP d n m => Generated.sub_sp_reg (arg d) (arg n) (arg m)
  | .addI d n i => Generated.add_imm (arg d) (arg n) (arg i)
  | .subI d n i => Generated.sub_imm (arg d) (arg n) (arg i)
  | .addsI d n i => Generated.adds_imm (arg d) (arg n) (arg i)
  | .subsI d n i => Generated.subs_imm (arg d) (arg n) (arg i)
  | .cmpI n i => Generated.cmp_imm (arg n) (arg i)
  | .cmnI n i => Generated.cmn_imm (arg n) (arg i)
  | .mov d n => Generated.mov_reg (arg d) (arg n)
  | .movSP d n => Generated.mov_sp (arg d) (arg n)
  | .neg d n => Generated.neg_reg (arg d) (arg n)
  | .cmp n m => Generated.cmp_reg (arg n) (arg m)
  | .movZ d i hw => Generated.movz (arg d) (arg i) (arg hw)
  | .movK d i hw => Generated.movk (arg d) (arg i) (arg hw)

structure Change where
  dst : Fin 32
  value : Word
  flags : Flags
  writeSP : Bool

/-- A comparison only changes the flags. XZR discards the value. -/
private def flagsOnly (f : Flags) : Change := ⟨31, 0, f, false⟩

def change (s : State) : Op → Change :=
  let r := fun i : Reg => readReg s i.toFin
  let p := fun i : Reg => readRegSP s i.toFin
  fun op => match op with
  | .add d n m => ⟨d.toFin, r n + r m, s.flags, false⟩
  | .sub d n m => ⟨d.toFin, r n - r m, s.flags, false⟩
  | .adds d n m => ⟨d.toFin, r n + r m, Mixed.plusFlags (r n) (r m), false⟩
  | .subs d n m => ⟨d.toFin, r n - r m, Mixed.minusFlags (r n) (r m), false⟩
  | .band d n m => ⟨d.toFin, r n &&& r m, s.flags, false⟩
  | .bor d n m => ⟨d.toFin, r n ||| r m, s.flags, false⟩
  | .xor d n m => ⟨d.toFin, r n ^^^ r m, s.flags, false⟩
  | .addSP d n m => ⟨d.toFin, p n + r m, s.flags, true⟩
  | .subSP d n m => ⟨d.toFin, p n - r m, s.flags, true⟩
  | .addI d n i => ⟨d.toFin, p n + i.setWidth 64, s.flags, true⟩
  | .subI d n i => ⟨d.toFin, p n - i.setWidth 64, s.flags, true⟩
  | .addsI d n i =>
    ⟨d.toFin, p n + i.setWidth 64, Mixed.plusFlags (p n) (i.setWidth 64), false⟩
  | .subsI d n i =>
    ⟨d.toFin, p n - i.setWidth 64, Mixed.minusFlags (p n) (i.setWidth 64), false⟩
  | .cmpI n i => flagsOnly (Mixed.minusFlags (p n) (i.setWidth 64))
  | .cmnI n i => flagsOnly (Mixed.plusFlags (p n) (i.setWidth 64))
  | .mov d n => ⟨d.toFin, r n, s.flags, false⟩
  | .movSP d n => ⟨d.toFin, p n, s.flags, true⟩
  | .neg d n => ⟨d.toFin, -(r n), s.flags, false⟩
  | .cmp n m => flagsOnly (Mixed.minusFlags (r n) (r m))
  | .movZ d i hw => ⟨d.toFin, i.setWidth 64 <<< (hw.toNat * 16), s.flags, false⟩
  | .movK d i hw =>
    let shift := hw.toNat * 16
    let kept := r d &&& ~~~(0xffff#64 <<< shift)
    ⟨d.toFin, kept ||| (i.setWidth 64 <<< shift), s.flags, false⟩

def eval (s : State) (op : Op) : State :=
  let effect := change s op
  let t := { s with pc := s.pc + 4, flags := effect.flags }
  if effect.writeSP then writeRegSP t effect.dst effect.value
  else writeReg t effect.dst effect.value

private theorem mask16 (i : BitVec 16) : (i.toNat &&& 0xffff) = i.toNat := by
  rw [show 0xffff = 2^16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt i.isLt]

theorem step_correct (s : State) (op : Op) (fetch : s.code s.pc.toNat = some (emit op)) :
    step s = some (eval s op) := by
  rw [step, fetch]
  cases op <;>
    simp (disch := decide) only [emit, decode_add_reg, decode_sub_reg, decode_adds_reg,
      decode_subs_reg, decode_and_reg, decode_orr_reg, decode_eor_reg, decode_add_sp_reg,
      decode_sub_sp_reg, decode_add_imm, decode_sub_imm, decode_adds_imm, decode_subs_imm,
      decode_cmp_imm, decode_cmn_imm, decode_mov_reg, decode_mov_sp, decode_neg_reg,
      decode_cmp_reg, decode_movz, decode_movk, reg, arg, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, exec, BitVec.shiftLeft_zero, Mixed.plus_correct, Mixed.minus_correct,
      mask16, BitVec.ofNat_toNat]
  all_goals first | rfl | simp only [eval, change, show readReg s 31 = 0#64 from rfl, BitVec.zero_or,
    show ∀ w, extendReg w 3 0 = w from fun w => by
      change w <<< 0 = w; rw [BitVec.shiftLeft_zero], BitVec.add_zero]
  all_goals rfl

private theorem frame (s : State) (op : Op) :
    (eval s op).code = s.code ∧ (eval s op).mem = s.mem ∧ (eval s op).pc = s.pc + 4 := by
  unfold eval
  dsimp only
  split
  · unfold writeRegSP
    split
    · exact ⟨rfl, rfl, rfl⟩
    · unfold writeReg; split <;> exact ⟨rfl, rfl, rfl⟩
  · unfold writeReg; split <;> exact ⟨rfl, rfl, rfl⟩

/-- Execute any finite sequence with arbitrary register dependencies, including
writes to SP, reads from XZR, and flag-setting arithmetic. -/
theorem program_correct (ops : List Op) (s : State)
    (image : Mixed.loaded s.code s.pc (ops.map emit)) :
    Mixed.run ops.length s = some (ops.foldl eval s) ∧
    (ops.foldl eval s).code = s.code ∧ (ops.foldl eval s).mem = s.mem ∧
    (ops.foldl eval s).pc = s.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction ops generalizing s with
  | nil => simp [Mixed.run]
  | cons op ops ih =>
    rw [List.map_cons, Mixed.loaded] at image
    obtain ⟨hc, hm, hp⟩ := frame s op
    have tail : Mixed.loaded (eval s op).code (eval s op).pc (ops.map emit) := by
      rw [hc, hp]
      exact image.2
    obtain ⟨ran, code, mem, pc⟩ := ih _ tail
    rw [List.length_cons, Mixed.run, step_correct s op image.1, List.foldl_cons]
    refine ⟨ran, code.trans hc, mem.trans hm, ?_⟩
    rw [pc, hp, BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add]
    rfl

/-- A contiguous word array at any aligned nonwrapping base instantiates
the load hypothesis, with no other restriction on the registers or data. -/
theorem image_correct (ops : List Op) (s : State) (base : Nat)
    (pc : s.pc = BitVec.ofNat 64 base)
    (code : s.code = Mixed.imageAt base (ops.map emit).toArray)
    (aligned : base % 4 = 0) (fits : base + 4 * ops.length ≤ 2^64) :
    Mixed.run ops.length s = some (ops.foldl eval s) := by
  apply (program_correct ops s ?_).1
  rw [pc, code]
  simpa using Mixed.loadedImage base (ops.map emit).toArray aligned (by simpa using fits)

end Backend.Arithmetic
