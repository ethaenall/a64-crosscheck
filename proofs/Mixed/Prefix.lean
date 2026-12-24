-- SPDX-License-Identifier: Apache-2.0
import Mixed.Basic
import Mixed.Source

/-! The PC advances by the width of the emitted block. A taken branch
consumes only one step, even though its block contains two words. -/
namespace Mixed
open A64

def advance (s : State) (op : Op) : State :=
  let u := update op (s.regs 0) (s.regs 1) s.flags
  { s with pc := s.pc + BitVec.ofNat 64 (4 * (lower op).length)
           regs := fun i => if i = 0 then u.1 else s.regs i
           flags := u.2.1 }

private theorem keep (s : State) :
    (fun i => if i = 0 then s.regs 0 else s.regs i) = s.regs := by
  funext i
  split <;> subst_vars <;> rfl

private theorem one (s : State) (op : Op) (short : (lower op).length = 1) :
    ∃ i, lower op = [i] ∧ decode (encode i) = some i ∧
      (update op (s.regs 0) (s.regs 1) s.flags).2.2 = 1 ∧ exec s i = advance s op := by
  cases op <;> first | contradiction | refine ⟨_, rfl, by decide, rfl, ?_⟩
  all_goals
    first
    | rfl
    | simp only [exec, BitVec.shiftLeft_zero, plus_correct, minus_correct]
      first | rfl | (simp only [advance, update, keep]; rfl)

private theorem branch (s : State) (op : Op) (long : (lower op).length ≠ 1)
    (nc : op ≠ .call) :
    ∃ i j, lower op = [i, j] ∧ decode (encode i) = some i ∧ decode (encode j) = some j ∧
      let n := (update op (s.regs 0) (s.regs 1) s.flags).2.2
      (n = 1 ∧ exec s i = advance s op) ∨
      (n = 2 ∧ exec s i = nextPc s ∧ exec (nextPc s) j = advance s op) := by
  cases op <;> first | contradiction | refine ⟨_, _, rfl, by decide, by decide, ?_⟩
  all_goals
    simp only [advance, update, lower, exec, BitVec.shiftLeft_zero,
      show ∀ f, condHolds f 0 = f.z from fun _ => rfl,
      show ∀ f, condHolds f 11 = (f.n != f.v) from fun _ => rfl,
      show ∀ f, condHolds f 2 = f.c from fun _ => rfl,
      show readReg s 0 = s.regs 0 from rfl]
    split
    · left; exact ⟨rfl, by rw [keep]; rfl⟩
    · right
      refine ⟨rfl, rfl, ?_⟩
      simp only [nextPc, BitVec.add_assoc]
      rfl

theorem prefix_correct (s : State) (op : Op) (ops : List Op)
    (nc : op ≠ .call) (image : loaded s.code s.pc (emit (op :: ops))) :
    run (update op (s.regs 0) (s.regs 1) s.flags).2.2 s = some (advance s op) ∧
      loaded (advance s op).code (advance s op).pc (emit ops) := by
  rw [layout] at image
  by_cases short : (lower op).length = 1
  · obtain ⟨i, form, dec, time, effect⟩ := one s op short
    rw [form] at image
    constructor
    · rw [time, fetch image.1 dec, effect]; rfl
    · simp only [advance, short]
      exact image.2
  · obtain ⟨i, j, form, di, dj, paths⟩ := branch s op short nc
    rw [form] at image
    constructor
    · rcases paths with ⟨n, effect⟩ | ⟨n, fall, effect⟩
      · rw [n, fetch image.1 di, effect]; rfl
      · rw [n, fetch image.1 di, fall, fetch (s := nextPc s) image.2.1 dj, effect]; rfl
    · have tail := image.2.2
      rw [BitVec.add_assoc] at tail
      simp only [advance, form]
      exact tail

end Mixed
