-- SPDX-License-Identifier: Apache-2.0
-- Concrete frame for the 134 mapping, plus the equal-result branch fault.
import Verification
open Current

open A64 Darwin.Write
set_option maxRecDepth 4096

def fixture (bs : List (BitVec 8)) (e : Nat) : State := {
  pc := 4096
  sp := 8192
  regs := fun i => if i = 0 then 12288 else if i = 9 then 85 else 0
  code := fun a => if 4096 ≤ a ∧ a % 4 = 0 then (pack bs)[(a - 4096) / 4]? else none
  mem := fun a =>
    if 4096 ≤ a ∧ a < 4364 then bs[a - 4096]?
    else if 8192 ≤ a ∧ a < 8208 then
      some (if a = 8192 then 68 else if a = 8200 then 128 else 0)
    else if 12288 ≤ a ∧ a < 12292 then
      some ((BitVec.ofNat 32 e).extractLsb' (8 * (a - 12288)) 8)
    else none
}

structure Observation where
  pc : Word
  x0 : Word
  x9 : Word
  fp : Word
  lr : Word
  sp : Word
  flags : Flags
  deriving DecidableEq

def observe (bs : List (BitVec 8)) (e n : Nat) : Option Observation :=
  (run n (fixture bs e)).map (fun t => ⟨t.pc, t.regs 0, t.regs 9, t.regs 29, t.regs 30, t.sp, t.flags⟩)

def hs := measured.set 8 0xa2

theorem table_107 : observe measured 107 12 =
    some ⟨128, -1131, 4330, 68, 128, 8208, { z := true, c := true }⟩ := by decide +kernel
theorem wrong_107 : observe hs 107 7 =
    some ⟨128, -1131, 85, 68, 128, 8208, { z := true, c := true }⟩ := by decide +kernel
theorem fallback_108 : observe measured 108 7 =
    some ⟨128, -1132, 85, 68, 128, 8208, { c := true }⟩ := by decide +kernel
theorem table_79 : observe measured 79 12 =
    some ⟨128, -134, 4274, 68, 128, 8208, { n := true }⟩ := by decide +kernel
theorem max_input : observe measured (2^31-1) 7 =
    some ⟨128, -2147484671, 85, 68, 128, 8208, { c := true }⟩ := by decide +kernel

#print axioms table_107
#print axioms wrong_107
#print axioms fallback_108
#print axioms table_79
#print axioms max_input

-- Supply all premises of the theorem at the boundary.

private def w : State := fixture measured 107
private def s : State := {w with
  regs := fun i => if i = 29 then 68 else if i = 30 then 128 else 0
  sp := 8208 }

private theorem fetch : loaded w.code w.pc (pack measured) := by
  repeat constructor

private theorem mapped (i : Nat) (lo : 20 ≤ i) (hi : i < 236) :
    w.mem (w.pc.toNat + i) = measured[i]? := by
  change (fixture measured 107).mem (4096 + i) = _
  unfold fixture
  dsimp only
  rw [if_pos (by omega), show 4096 + i - 4096 = i by omega]

theorem witnessed_107 :
    (∃ g, run 3 w = some g ∧ g.pc = 4108) ∧
    ∃ y, run 12 w = some y ∧ y.pc = 128 ∧ y.sp = 8208 ∧ y.regs 29 = 68 ∧
      y.regs 30 = 128 ∧ y.regs 0 = -1131 ∧ y.regs 9 = 4330 ∧ y.flags = { z := true, c := true } := by
  exact measured_return (w := w) (s := s) (e := 107) (addr := 12288)
    fetch (by decide +kernel) mapped rfl rfl (by decide) (by decide) rfl rfl rfl rfl

#print axioms witnessed_107
