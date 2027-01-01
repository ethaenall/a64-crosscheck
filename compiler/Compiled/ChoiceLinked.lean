-- SPDX-License-Identifier: Apache-2.0
import Compiled.ChoiceWords

namespace Compiled
open A64

def choiceStart (b : Bool) : State :=
  { callerStart with code := fun a =>
    if a < fnPC.toNat then Mixed.imageAt mainPC.toNat (choiceMain b) a
    else Mixed.imageAt fnPC.toNat (choiceWords b) a }

def entry (b : Bool) := (Mixed.run 10 (choiceStart b)).getD callerStart

theorem choice_called (b : Bool) :
    (Mixed.run 10 (choiceStart b)).map (fun s => (s.pc, s.regs 0, s.regs 1, s.regs 30, s.sp)) =
      some (fnPC, if b then 61 else 19, if b then 19 else 61, mainPC + 44,
        callerStart.sp - 192) := by
  cases b <;> decide +kernel

theorem choice_loaded (b : Bool) : ChoiceLoaded b (entry b) := by
  unfold ChoiceLoaded
  cases b <;> decide +kernel

theorem choice_main_returns (b : Bool) :
    (Mixed.run 39 (choiceStart b)).map (fun s =>
      ((s.pc, s.regs 0, s.sp), (s.regs 19, s.regs 20), (s.regs 29, s.regs 30))) =
      some ((callerStart.regs 30, 42, callerStart.sp), (callerStart.regs 19,
        callerStart.regs 20), (callerStart.regs 29, callerStart.regs 30)) := by
  cases b <;> decide +kernel

def choiceArgs (b : Bool) (x y : Word) : State :=
  { entry b with regs := fun i => if i = 0 then x else if i = 1 then y else (entry b).regs i }

private theorem linkedChoice (b : Bool) (x y : Word) :
    ∃ t, Mixed.Finishes 18 (choiceArgs b x y) t ∧ ChoiceReturns b (choiceArgs b x y) t ∧
      t.pc = mainPC + 44 ∧ (t.regs 0).toNat = selectValue b x y := by
  have lo : (entry b).sp.toNat < Mixed.limit := by cases b <;> decide +kernel
  have link : ((entry b).regs 30).toNat < Mixed.limit := by cases b <;> decide +kernel
  have room : ((entry b).regs 28).toNat + 192 ≤ (entry b).sp.toNat := by cases b <;> decide +kernel
  have pc : (entry b).regs 30 = mainPC + 44 := by cases b <;> decide +kernel
  obtain ⟨t, done, post⟩ := choice_correct b (choiceArgs b x y) (choice_loaded b) lo link room
  exact ⟨t, done, post, post.pc.trans pc, post.value⟩

theorem linked_minimum (x y : Word) :
    ∃ t, Mixed.Finishes 18 (choiceArgs false x y) t ∧ ChoiceReturns false (choiceArgs false x y) t ∧
      t.pc = mainPC + 44 ∧ (t.regs 0).toNat = min x.toNat y.toNat :=
  linkedChoice false x y

theorem linked_maximum (x y : Word) :
    ∃ t, Mixed.Finishes 18 (choiceArgs true x y) t ∧ ChoiceReturns true (choiceArgs true x y) t ∧
      t.pc = mainPC + 44 ∧ (t.regs 0).toNat = max x.toNat y.toNat :=
  linkedChoice true x y

end Compiled
