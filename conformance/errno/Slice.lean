-- SPDX-License-Identifier: Apache-2.0
import Image
namespace Darwin
open A64

-- Offsets are relative to CMP. Only X0, X9, PC and flags vary between steps.
def frame (s : State) (offset x y : Word) (f : Flags) : State :=
  { s with
    pc := first + offset
    code := linkedCode
    mem := linkedMemory
    flags := f
    regs := fun i => if i = 0 then x else if i = 9 then y else s.regs i }

def flags (x : Word) := addFlags x (~~~(107#64)) 1

-- B.HI tests unsigned carry and nonzero after CMP X0, #107.
theorem higher (x : Word) : condHolds (flags x) 8 = true ↔ 107 < x.toNat := by
  rw [show ∀ f, condHolds f 8 = (f.c && !f.z) from fun _ => rfl]
  simp only [flags, addFlags, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_not, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 by rfl]
  have h := x.isLt
  omega

-- ADR addresses the table between B and ADD. The branch skips all 108 bytes.
def base : Word := first + 16

def readByte (x : Word) : Word :=
  load { regs := fun _ => 0, mem := linkedMemory, pc := 0, sp := 0, code := linkedCode }
    0 (registerTarget (base + x))

variable (s : State) (x y : Word) (f : Flags)

theorem write0 (p v : Word) : writeReg (frame s p x y f) 0 v = frame s p v y f := by
  simp [writeReg, frame]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h]

theorem write9 (p v : Word) : writeReg (frame s p x y f) 9 v = frame s p x v f := by
  simp [writeReg, frame, show ((9 : Fin 32).val == 31) = false by rfl]
  congr 1
  funext i
  by_cases h : i = 9 <;> simp [h]

theorem cmpStep : step (frame s 0 x y f) = some (frame s 4 x y (flags x)) := by
  rfl

theorem guardStep : step (frame s 4 x y f) = some
    (if condHolds f 8 then frame s 132 x y f else frame s 8 x y f) := by
  rfl

theorem adrStep : step (frame s 8 x y f) = some (frame s 12 x base f) := by
  exact congrArg some (write9 s x y f 12 base)

theorem branchStep : step (frame s 12 x y f) = some (frame s 124 x y f) := by
  rfl

theorem addStep : step (frame s 124 x base f) = some (frame s 128 x (base + x) f) := by
  change some (writeReg (frame s 128 x base f) 9 (base + (x <<< 0))) = _
  simp only [BitVec.shiftLeft_zero, write9]

theorem loadStep : step (frame s 128 x (base + x) f) =
    some (frame s 132 (readByte x) (base + x) f) := by
  change some (writeReg (frame s 132 x (base + x) f) 0
    (load (frame s 128 x (base + x) f) 0 (registerTarget (base + x + 0)))) = _
  rw [show base + x + 0 = base + x by simp, write0]
  rfl

theorem negStep : step (frame s 132 x y f) = some (frame s 136 (0 - x) y f) := by
  change some (writeReg (frame s 136 x y f) 0 (0 - (x <<< 0))) = _
  simp only [BitVec.shiftLeft_zero, write0]
  rfl

end Darwin
