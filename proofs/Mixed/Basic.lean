-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Ethan's Foundation #293 for flag-changing programs and dynamic step counts.
import A64

namespace Mixed
open A64

/-- Run exactly n machine instructions, including fetch and decode. -/
def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => step s >>= run n

def imageAt (pc : Nat) (words : Array (BitVec 32)) (a : Nat) : Option (BitVec 32) :=
  if a < pc || a % 4 != 0 then none else words[(a - pc) / 4]?

def loaded (code : Nat → Option (BitVec 32)) : Word → List (BitVec 32) → Prop
  | _, [] => True
  | pc, w :: ws => code pc.toNat = some w ∧ loaded code (pc + 4) ws

private theorem loadedOfIndex (code : Nat → Option (BitVec 32)) (pc : Nat)
    (words : List (BitVec 32)) (fits : pc + 4 * words.length ≤ 2^64)
    (get : ∀ i, i < words.length → code (pc + 4*i) = words[i]?) :
    loaded code (BitVec.ofNat 64 pc) words := by
  induction words generalizing pc with
  | nil => exact True.intro
  | cons w ws ih =>
    simp only [List.length_cons] at fits get
    constructor
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa using get 0 (by omega)
    · have shift : BitVec.ofNat 64 pc + 4 = BitVec.ofNat 64 (pc+4) := by
        rw [BitVec.ofNat_add]; rfl
      rw [shift]
      apply ih _ (by omega)
      intro i hi
      rw [show pc + 4 + 4*i = pc + 4*(i+1) by omega, get (i+1) (by omega)]
      rfl

/-- The array used by the hardware comparison meets the theorem's load
hypothesis at every aligned base where the code fits. -/
theorem loadedImage (pc : Nat) (words : Array (BitVec 32)) (aligned : pc % 4 = 0)
    (fits : pc + 4 * words.size ≤ 2^64) :
    loaded (imageAt pc words) (BitVec.ofNat 64 pc) words.toList := by
  apply loadedOfIndex _ _ _ (by simpa using fits)
  intro i _
  have ok : (pc + 4*i) % 4 = 0 := by omega
  simp [imageAt, ok, show ¬pc + 4*i < pc by omega]

/-- The caller can observe every register, the flags, and all memory
outside the space used by the callee. -/
structure Returns (s t : State) (result : Word) (flagsOut : Flags) (space : Nat) : Prop where
  value : t.regs 0 = result
  other : ∀ i, i ≠ 0 → t.regs i = s.regs i
  pc : t.pc = s.regs 30
  sp : t.sp = s.sp
  flags : t.flags = flagsOut
  code : t.code = s.code
  mem : ∀ a : Nat, a < s.sp.toNat - space ∨ s.sp.toNat ≤ a → t.mem a = s.mem a

theorem fetch {s : State} {i : Instr} (word : s.code s.pc.toNat = some (encode i))
    (roundtrip : decode (encode i) = some i) (n : Nat) :
    run (n+1) s = run n (exec s i) := by
  simp [run, step, word, roundtrip]

theorem appendRun (n m : Nat) (s : State) :
    run (n+m) s = run n s >>= run m := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step s <;> simp [ih]

end Mixed
