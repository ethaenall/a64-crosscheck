-- SPDX-License-Identifier: Apache-2.0
import A64

/-! Little-endian views of the two memory maps. Open stores a doubleword
at its starting address, so use aligned eight-byte cells for the byte view.
Foundation stores individual bytes. Unmapped data reads as zero. -/
namespace Backend.Bytes
open A64

abbrev Byte := BitVec 8
abbrev Map (n : Nat) := Nat → Option (BitVec n)

def pack (f : Nat → Byte) : (n : Nat) → BitVec (n * 8)
  | 0 => 0
  | n+1 => (f n ++ pack f n).cast (by omega)

theorem pack_bit (f : Nat → Byte) (n i : Nat) (lt : i < n * 8) :
    (pack f n).getLsbD i = (f (i / 8)).getLsbD (i % 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    split
    · apply ih; assumption
    · rw [show i / 8 = n by omega, show i % 8 = i - n * 8 by omega]

def get {n : Nat} (m : Map n) (a : Nat) : Byte :=
  if n = 8 then ((m a).getD 0).setWidth 8
  else ((m (a / 8 * 8)).getD 0).extractLsb' (a % 8 * 8) 8

def put {n : Nat} (m : Map n) (a : Nat) (x : Byte) : Map n :=
  if n = 8 then fun i => if i = a then some (x.setWidth n) else m i
  else
    let base := a / 8 * 8
    -- Read the previous cell once. Calling get per preserved byte would
    -- branch seven ways at every layer of the functional store chain.
    let old := (m base).getD 0
    let cell := pack (fun j => if base + j = a then x else old.extractLsb' (j*8) 8) 8
    fun i => if i = base then some (cell.setWidth n) else m i

theorem byte_update {n : Nat} (width : n = 8 ∨ n = 64) (m : Map n) (a b : Nat) (x : Byte) :
    get (put m a x) b = if b = a then x else get m b := by
  rcases width with rfl | rfl
  · by_cases h : b = a <;> simp [get, put, h]
  by_cases same : b / 8 * 8 = a / 8 * 8
  · conv => lhs; unfold get put
    simp only [show ¬ (64 = 8) by decide, if_false, if_pos same, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, pack_bit _ _ _ (by omega)]
    simp only [show b % 8 * 8 + i < 64 by omega, hi, decide_true, Bool.true_and,
      show (b % 8 * 8 + i) / 8 = b % 8 by omega,
      show (b % 8 * 8 + i) % 8 = i by omega, show a / 8 * 8 + b % 8 = b by omega]
    by_cases h : b = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp only [get, show ¬ (64 = 8) by decide, if_false, same]
  · simp [get, put, same, show b ≠ a by omega]

def store {n : Nat} (m : Map n) (a : Nat) (x : Word) : Nat → Map n
  | 0 => m
  | k+1 => put (store m a x k) (a+k) (x.extractLsb' (k*8) 8)

theorem store_effect {n : Nat} (width : n = 8 ∨ n = 64) (m : Map n) (a b : Nat)
    (x : Word) (k : Nat) :
    get (store m a x k) b =
      if a ≤ b ∧ b < a+k then x.extractLsb' ((b-a)*8) 8 else get m b := by
  induction k with
  | zero => rw [store, if_neg (by omega)]
  | succ k ih =>
    rw [store, byte_update width, ih]
    repeat' split
    all_goals first | rfl | omega | congr 1; omega

def load {n : Nat} (m : Map n) (a k : Nat) : BitVec (k * 8) :=
  pack (fun i => get m (a+i)) k

/-- All transferred bits survive a reload, including across cell boundaries. -/
theorem reload {n : Nat} (width : n = 8 ∨ n = 64) (m : Map n) (a k : Nat) (x : Word) :
    load (store m a x k) a k = x.setWidth (k * 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [load, pack_bit _ _ _ h, store_effect width, if_pos (by omega),
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  simp only [show i % 8 < 8 by omega, h, decide_true, Bool.true_and,
    show (a + i / 8 - a) * 8 + i % 8 = i by omega]

end Backend.Bytes
