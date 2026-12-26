-- SPDX-License-Identifier: Apache-2.0
import Mixed.Frame

/-! Store and recover the compiler's register pairs in word memory with user-address tagging. -/
namespace Compiled.Pair
open A64

def slot (fp : Word) (imm : Nat) := registerTarget (fp + pairOffset imm)

theorem slotLow (fp : Word) (imm : Nat)
    (lo : (fp + pairOffset imm).toNat < Mixed.limit) :
    slot fp imm = fp + pairOffset imm := by
  unfold slot registerTarget
  split
  · rfl
  · unfold Mixed.limit at lo
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x00FFFFFFFFFFFFFF : Word).toNat = 2^56 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

def writePair (s : State) (a x y : Word) : State :=
  {s with mem := fun i => if i == a.toNat then some x
    else if i == (a+8).toNat then some y else s.mem i}

def read (s : State) (a : Word) : Word :=
  match s.mem a.toNat with
  | some w => w
  | none => 0

theorem apart (s : State) (a x y : Word) (i : Nat) (bound : a.toNat + 16 ≤ 2^64)
    (out : i < a.toNat ∨ a.toNat + 16 ≤ i) : (writePair s a x y).mem i = s.mem i := by
  have off : (a + 8).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  simp only [writePair, beq_iff_eq, if_neg (show i ≠ a.toNat by omega),
    if_neg (show i ≠ (a + 8).toNat by omega)]

theorem pairRead (s : State) (a x y : Word) (_bound : a.toNat + 16 ≤ 2^64) :
    read (writePair s a x y) a = x ∧ read (writePair s a x y) (a+8) = y := by
  have diff : (a + 8).toNat ≠ a.toNat := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  simp only [read, writePair, beq_iff_eq, if_true, if_neg diff]
  exact ⟨trivial, trivial⟩

theorem pairAfter (s : State) (a x y b : Word)
    (lo : a.toNat + 16 ≤ b.toNat) (_hi : b.toNat + 8 ≤ 2^64) :
    read (writePair s a x y) b = read s b := by
  rw [read, apart _ _ _ _ _ (by omega) (.inr lo)]
  rfl

end Compiled.Pair
