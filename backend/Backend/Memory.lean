-- SPDX-License-Identifier: Apache-2.0
import Backend.Dispatch
import Compiled.Pair

namespace Backend.Memory
open A64 Backend.Access Backend.Bridge

def bytes (w : BitVec 2) : Nat := 2^w.toNat

def Fits9 (off : Word) : Prop := -256 ≤ off.toInt ∧ off.toInt ≤ 255

theorem signed_offset (off : Word) (fit : Fits9 off) :
    (off.setWidth 9).signExtend 64 = off := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  unfold Fits9 BitVec.toInt at *
  rw [BitVec.toNat_setWidth]
  split <;> split <;> omega

/-- The exact load_at/store_at scaled guard. Alignment applies to the byte
displacement. LDUR/STUR instead accept any signed nine-bit byte count. -/
theorem scale (w : BitVec 2) (a : Nat) :
    a % bytes w = 0 ∧ a / bytes w < 4096 ↔
    ∃ u : BitVec 12, u.toNat * bytes w = a := by
  constructor
  · rintro ⟨aligned, fit⟩
    refine ⟨BitVec.ofNat 12 (a / bytes w), ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)]
  · rintro ⟨u, rfl⟩
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (show 0 < bytes w from Nat.two_pow_pos _)]
    exact ⟨rfl, u.isLt⟩

def Valid (k : Kind) (w : BitVec 2) : Prop :=
  match k with
  | .store | .zero => True
  | .signed => w ≠ 3
  | .signedW => w.toNat < 2

def scaled (k : Kind) (w : BitVec 2) (t n u : BitVec 32) : BitVec 32 :=
  match k with
  | .store => Generated.str_uoff w t n u
  | .zero => Generated.ldr_uoff w t n u
  | .signed => w ++ 0xe6#8 ++ u.setWidth 12 ++ n.setWidth 5 ++ t.setWidth 5
  | .signedW => w ++ 0xe7#8 ++ u.setWidth 12 ++ n.setWidth 5 ++ t.setWidth 5

def idx : Mode → BitVec 2
  | .offset => 0
  | .pre => 3
  | .post => 1

def indexed (k : Kind) (w : BitVec 2) (t n : BitVec 32) (off : Word) (mode : Mode) : BitVec 32 :=
  let tag : BitVec 9 := match k with
    | .store => 0x1c0
    | .zero => 0x1c2
    | .signed => 0x1c4
    | .signedW => 0x1c6
  w ++ tag ++ off.setWidth 9 ++ idx mode ++ n.setWidth 5 ++ t.setWidth 5

theorem unscaled (w : BitVec 2) (t n : BitVec 32) (off : Word) :
    Generated.ldur w t n off = indexed .zero w t n off .offset ∧
    Generated.stur w t n off = indexed .store w t n off .offset := by
  rw [Layout.ldur, Layout.stur]
  exact ⟨rfl, rfl⟩

private theorem widths (w : BitVec 2) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
  revert w; decide

local macro "fields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [Dispatch.Header, parse,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, or_true, false_or, true_or])

private theorem valid_access (k : Kind) (w : BitVec 2) (t n : Fin 32) (mode : Mode)
    (delta : Word) (valid : Valid k w) :
    access (match k with | .store => 0 | .zero => 1 | .signed => 2 | .signedW => 3)
      w t n mode delta = some (.transfer k w t n mode delta) := by
  cases k <;> simp only [Valid] at valid <;> simp +ground [access, valid]
  exact valid

theorem decode_scaled (k : Kind) (w : BitVec 2) (t n u : BitVec 32)
    (valid : Valid k w) (small : w ≠ 3) :
    Miss (scaled k w t n u) ∧ parse (scaled k w t n u) =
      some (.transfer k w (reg t) (reg n) .offset
        (BitVec.ofNat 64 ((u.setWidth 12).toNat * bytes w))) := by
  constructor
  · apply Dispatch.miss
    rcases widths w with rfl | rfl | rfl | rfl
    all_goals first | contradiction | cases k <;> simp only [scaled, Layout.ldr_uoff, Layout.str_uoff] <;> fields
  · rw [← valid_access _ _ _ _ _ _ valid]
    cases k <;> simp only [scaled, Layout.ldr_uoff, Layout.str_uoff] <;> fields
    all_goals rfl

def Safe (mode : Mode) (t n : BitVec 32) : Prop :=
  mode = .offset ∨ (reg n).val = 31 ∨ reg n ≠ reg t

theorem decode_indexed (k : Kind) (w : BitVec 2) (t n : BitVec 32) (off : Word)
    (mode : Mode) (valid : Valid k w) (safe : Safe mode t n) :
    Miss (indexed k w t n off mode) ∧ parse (indexed k w t n off mode) =
      some (.transfer k w (reg t) (reg n) mode ((off.setWidth 9).signExtend 64)) := by
  constructor
  · apply Dispatch.miss
    rcases widths w with rfl | rfl | rfl | rfl <;> cases k <;> simp only [indexed] <;> fields
  · rw [← valid_access _ _ _ _ _ _ valid]
    have ok : mode = .offset ∨ ((reg n).val != 31 && reg n == reg t) = false := by
      rcases safe with h | h | h
      · exact Or.inl h
      · right; rw [h]; simp only [bne_self_eq_false, Bool.false_and]
      · right; rw [beq_eq_false_iff_ne.mpr h, Bool.and_false]
    cases k <;> cases mode <;> simp only [indexed, idx] <;> fields
    all_goals simp_all only [reg, Bool.false_or, Bool.false_eq_true, if_false,
      false_or, reduceCtorEq]

theorem step_scaled (s : State) (k : Kind) (w : BitVec 2) (t n u : BitVec 32)
    (valid : Valid k w) (small : w ≠ 3) (bounded : u.toNat < 4096)
    (fetch : s.code s.pc.toNat = some (scaled k w t n u)) :
    Access.step s = some (transfer s k w (reg t)
      (readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * bytes w))) := by
  obtain ⟨miss, parsed⟩ := decode_scaled k w t n u valid small
  rw [fetched miss parsed fetch, execute, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bounded]

theorem step_indexed (s : State) (k : Kind) (w : BitVec 2) (t n : BitVec 32)
    (off : Word) (mode : Mode) (valid : Valid k w) (safe : Safe mode t n) (fit : Fits9 off)
    (fetch : s.code s.pc.toNat = some (indexed k w t n off mode)) :
    let base := readRegSP s (reg n)
    let ptr := base + off
    Access.step s = some (match mode with
      | .offset => transfer s k w (reg t) ptr
      | .pre => writeRegSP (transfer s k w (reg t) ptr) (reg n) ptr
      | .post => writeRegSP (transfer s k w (reg t) base) (reg n) ptr) := by
  obtain ⟨miss, parsed⟩ := decode_indexed k w t n off mode valid safe
  rw [fetched miss parsed fetch, signed_offset off fit]
  cases mode <;> rfl

/-- A narrow spill followed by a reload from the same address. This
includes an arbitrary old cell, sign propagation and the W destination. -/
theorem spill_reload (s : State) (w : BitVec 2) (t d : Fin 32) (addr : Word) :
    let u := transfer s .store w t addr
    let low := (readReg s t).setWidth (bytes w * 8)
    transfer u .zero w d addr = writeReg (nextPc u) d (low.setWidth 64) ∧
    transfer u .signed w d addr = writeReg (nextPc u) d (low.signExtend 64) ∧
    transfer u .signedW w d addr = writeReg (nextPc u) d ((low.signExtend 32).setWidth 64) := by
  have eq := Bytes.reload (by first | left; rfl | right; rfl) s.mem addr.toNat (bytes w) (readReg s t)
  simp only [transfer, bytes] at eq ⊢
  rw [eq]
  exact ⟨rfl, rfl, rfl⟩

/-- The shared models own the X unsigned-offset forms. Express a store
as one word in Open and eight little-endian bytes in Foundation. -/
def write64 {n : Nat} (m : Bytes.Map n) (a x : Word) : Bytes.Map n :=
  if n = 64 then fun i => if i == a.toNat then some (x.setWidth n) else m i
  else fun i =>
    let j := (BitVec.ofNat 64 i - a).toNat
    if i < 2^64 ∧ j < 8 then some (x.extractLsb' (8*j) n) else m i

private theorem untag (a : Word) (lo : a.toNat < Mixed.limit) :
    Compiled.Pair.slot a 0 = a := by
  have z : a + pairOffset 0 = a := BitVec.add_zero _
  exact (Compiled.Pair.slotLow a 0 (by rw [z]; exact lo)).trans z

theorem step_ldr64 (s : State) (t n u : BitVec 32) (bounded : u.toNat < 4096)
    (lo : (readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)).toNat < Mixed.limit)
    (fetch : s.code s.pc.toNat = some (Generated.ldr_uoff 3 t n u)) :
    A64.step s = some (writeReg (nextPc s) (reg t)
      (Compiled.Pair.read s (readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)))) := by
  simp only [A64.step, fetch, decode_ldr_uoff, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bounded]
  let a := readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)
  have raw : exec s (.ldr (reg t) (reg n) u.toNat) =
      writeReg (nextPc s) (reg t) (Compiled.Pair.read s (Compiled.Pair.slot a 0)) := by
    unfold Compiled.Pair.slot
    rw [show a + pairOffset 0 = a from BitVec.add_zero _]
    rfl
  rw [raw, untag a lo]

theorem step_str64 (s : State) (t n u : BitVec 32) (bounded : u.toNat < 4096)
    (lo : (readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)).toNat < Mixed.limit)
    (fetch : s.code s.pc.toNat = some (Generated.str_uoff 3 t n u)) :
    let a := readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)
    A64.step s = some {nextPc s with mem := write64 s.mem a (readReg s (reg t))} := by
  simp only [A64.step, fetch, decode_str_uoff, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bounded]
  let a := readRegSP s (reg n) + BitVec.ofNat 64 (u.toNat * 8)
  have raw : exec s (.str (reg t) (reg n) u.toNat) =
      {nextPc s with mem := write64 s.mem (Compiled.Pair.slot a 0) (readReg s (reg t))} := by
    unfold Compiled.Pair.slot
    rw [show a + pairOffset 0 = a from BitVec.add_zero _]
    rfl
  rw [raw, untag a lo]

theorem reserved :
    ([0xf9800000#32, 0xb9c00000#32, 0x38000800#32, 0xf8408c00#32, 0xf8008400#32,
      0x9a800800#32, 0xba800000#32].all fun w => (parse w).isNone) = true := by
  decide +kernel

end Backend.Memory
