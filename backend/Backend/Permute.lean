-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge
import Backend.Bytes

namespace Backend.Permute
open A64 Backend.Bridge

inductive Kind where
  | rbit | rev16 | rev32 | rev64 | clz | half | word

def emit : Kind → BitVec 32 → BitVec 32 → BitVec 32
  | .rbit => Generated.rbit
  | .rev16 => Generated.rev16
  | .rev32 => Generated.rev32
  | .rev64 => Generated.rev64
  | .clz => Generated.clz
  -- REV16 X and REV32 X are local additions. Both operate on all eight bytes.
  | .half => fun d n => 0xdac0#16 ++ 1#6 ++ n.setWidth 5 ++ d.setWidth 5
  | .word => fun d n => 0xdac0#16 ++ 2#6 ++ n.setWidth 5 ++ d.setWidth 5

def parse (w : BitVec 32) : Option (Kind × Fin 32 × Fin 32) :=
  let op := w.extractLsb' 10 6
  let tag := w.extractLsb' 16 16
  let mk := fun k => some (k, (w.extractLsb' 0 5).toFin, (w.extractLsb' 5 5).toFin)
  if tag == 0xdac0 then
    if op == 0 then mk .rbit else if op == 1 then mk .half else if op == 2 then mk .word
    else if op == 3 then mk .rev64 else if op == 4 then mk .clz else none
  else if tag == 0x5ac0 then
    if op == 1 then mk .rev16 else if op == 2 then mk .rev32 else none
  else none

-- The two W encodings clear the upper half. REV16 swaps each pair of bytes.
def swap (x : Word) (mask : Nat) (bytes : Nat) : Word :=
  (Bytes.pack (fun j => x.extractLsb' ((j ^^^ mask) * 8) 8) bytes).setWidth 64

def value (x : Word) : Kind → Word
  | .rbit => x.reverse
  | .rev16 => swap x 1 4
  | .rev32 => swap x 3 4
  | .rev64 => swap x 7 8
  | .clz => x.clz
  | .half => swap x 1 8
  | .word => swap x 3 8

def step (s : State) : Option State := do
  let (k, d, n) ← s.code s.pc.toNat >>= parse
  return writeReg (nextPc s) d (value (readReg s n) k)

theorem decode_unary (k : Kind) (d n : BitVec 32) :
    parse (emit k d n) = some (k, reg d, reg n) := by
  cases k <;> simp only [emit, Layout.rbit, Layout.rev16, Layout.rev32, Layout.rev64, Layout.clz]
  all_goals simp +ground (disch := decide) only [parse, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true]

theorem step_unary (s : State) (k : Kind) (d n : BitVec 32)
    (h : s.code s.pc.toNat = some (emit k d n)) :
    step s = some (writeReg (nextPc s) (reg d) (value (readReg s (reg n)) k)) := by
  simp [step, h, decode_unary]

theorem swap_bit (x : Word) (mask bytes i : Nat) (h : i < 64) (k : i < bytes * 8) :
    (swap x mask bytes).getLsbD i = x.getLsbD (((i / 8) ^^^ mask) * 8 + i % 8) := by
  rw [swap, BitVec.getLsbD_setWidth, Bytes.pack_bit _ _ _ k, BitVec.getLsbD_extractLsb']
  simp [h, show i % 8 < 8 by omega]

private theorem undo (x : Word) (m n : Nat) (bound : n * 8 ≤ 64)
    (table : ∀ i : Fin 64, i.val < n * 8 →
      let j := (i.val / 8 ^^^ m) * 8 + i.val % 8
      j < n * 8 ∧ (j / 8 ^^^ m) * 8 + j % 8 = i.val) :
    swap (swap x m n) m n = (x.setWidth (n*8)).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases k : i < n*8
  · obtain ⟨a,b⟩ := table ⟨i,h⟩ k
    rw [swap_bit _ _ _ i h k, swap_bit _ _ _ _ (Nat.lt_of_lt_of_le a bound) a, b]
    simp [h,k]
  · unfold swap
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt k)]
    simp [k]

theorem twice (x : Word) :
    value (value x .rbit) .rbit = x ∧ value (value x .rev64) .rev64 = x ∧
    value (value x .rev32) .rev32 = (x.setWidth 32).setWidth 64 ∧
    value (value x .rev16) .rev16 = (x.setWidth 32).setWidth 64 := by
  refine ⟨BitVec.reverse_reverse_eq, ?_, undo x 3 4 (by decide) (by decide +kernel),
    undo x 1 4 (by decide) (by decide +kernel)⟩
  simpa [value] using undo x 7 8 (by decide) (by decide +kernel)

theorem reverse_lanes (x : Word) :
    value (value x .half) .half = x ∧ value (value x .word) .word = x := by
  constructor
  · simpa [value] using undo x 1 8 (by decide) (by decide +kernel)
  · simpa [value] using undo x 3 8 (by decide) (by decide +kernel)

theorem clz_bounds (x : Word) :
    (value x .clz = 64 ↔ x = 0) ∧
    (x ≠ 0 → 2 ^ (63 - x.clz.toNat) ≤ x.toNat) ∧ x.toNat < 2 ^ (64 - x.clz.toNat) :=
  ⟨BitVec.clz_eq_iff_eq_zero, BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide),
    BitVec.toNat_lt_two_pow_sub_clz⟩

end Backend.Permute
