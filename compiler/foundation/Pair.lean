-- SPDX-License-Identifier: Apache-2.0
import Mixed.Frame

/-! Store and recover the compiler's register pairs in byte-addressed memory. -/
namespace Compiled.Pair
open A64

def slot (fp : Word) (imm : Nat) := fp + pairOffset imm

theorem slotLow (fp : Word) (imm : Nat)
    (_lo : (fp + pairOffset imm).toNat < Mixed.limit) :
    slot fp imm = fp + pairOffset imm := rfl

def writePair (s : State) (a x y : Word) : State :=
  writeMem (writeMem s a x) (a+8) y

abbrev read := readMem

theorem apart (s : State) (a x y : Word) (i : Nat) (bound : a.toNat + 16 ≤ 2^64)
    (out : i < a.toNat ∨ a.toNat + 16 ≤ i) : (writePair s a x y).mem i = s.mem i := by
  have off : (a + 8).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  simp only [writePair, writeMem, BitVec.toNat_sub, BitVec.toNat_ofNat, off]
  split <;> first | omega | split <;> first | rfl | omega

theorem pairRead (s : State) (a x y : Word) (_bound : a.toNat + 16 ≤ 2^64) :
    read (writePair s a x y) a = x ∧ read (writePair s a x y) (a+8) = y := by
  unfold read writePair
  rw [A64Test.readMem_writeMem_apart, A64Test.readMem_writeMem, A64Test.readMem_writeMem]
  · exact ⟨rfl, rfl⟩
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega

theorem pairAfter (s : State) (a x y b : Word)
    (lo : a.toNat + 16 ≤ b.toNat) (hi : b.toNat + 8 ≤ 2^64) :
    read (writePair s a x y) b = read s b := by
  unfold read writePair
  have off : (a + 8).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  rw [A64Test.readMem_writeMem_apart, A64Test.readMem_writeMem_apart] <;>
    rw [BitVec.toNat_sub] <;> omega

end Compiled.Pair
