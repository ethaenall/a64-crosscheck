-- SPDX-License-Identifier: Apache-2.0
import Backend.Indirect
import Compiled.Stack

/-! Fetch a complete indirect call wrapper including the two returns.
The leaf at X16 consists of RET. A nested call overwrites X30, so the
outer return must recover the saved copy from the 16-byte frame. -/
namespace Backend.CallFrame
open A64 Backend.Bridge Backend.Generated

def wrapper := [stp_pre 29 30 31 (-2), mov_sp 29 31, blr 16,
                mov_sp 31 29, ldp_post 29 30 31 2, RET]

private theorem follow {s : State} {w : BitVec 32} {op : Instr} (n : Nat)
    (word : s.code s.pc.toNat = some w) (decoded : decode w = some op) :
    Extra.run (n+1) s = Extra.run n (exec s op) := by
  have h : A64.step s = some (exec s op) := by simp only [A64.step, word, decoded]
  rw [Extra.run, Extra.step_of_shared h]
  rfl

private theorem append {s t : State} {n : Nat} (m : Nat)
    (first : Extra.run n s = some t) : Extra.run (n+m) s = Extra.run m t := by
  induction n generalizing s with
  | zero =>
    have eq : s = t := Option.some.inj first
    rw [Nat.zero_add, eq]
  | succ n ih =>
    rw [Nat.succ_add, Extra.run]
    rw [Extra.run] at first
    cases h : Extra.step s with
    | none => simp [h] at first
    | some u =>
      rw [h] at first
      exact ih (s := u) first

private theorem epilogue (s : State)
    (loaded : Mixed.loaded s.code s.pc [mov_sp 31 29, ldp_post 29 30 31 2, RET]) :
    Extra.run 3 s = some (Compiled.restore s) := by
  let t := exec s (.addImm 31 29 0)
  let u := exec t (.ldp 29 30 31 1 2)
  rw [follow 2 loaded.1 (decode_mov_sp 31 29)]
  change Extra.run 2 t = _
  rw [follow (s := t) 1 loaded.2.1
    (decode_ldp_post 29 30 31 2 (Or.inl rfl) (by decide))]
  change Extra.run 1 u = _
  rw [follow (s := u) 0 loaded.2.2.1 decode_RET]
  rfl

private theorem save_state (s : State) :
    (Compiled.save s).code = s.code ∧ (Compiled.save s).flags = s.flags := by
  simp +ground only [Compiled.save, exec, writeRegSP, writeReg, nextPc, if_true, if_false,
    Bool.false_eq_true]
  constructor <;> trivial

private theorem restore_state (s : State) :
    (Compiled.restore s).code = s.code ∧ (Compiled.restore s).flags = s.flags ∧
    (Compiled.restore s).mem = s.mem := by
  exact ⟨rfl, rfl, rfl⟩

private def back (s : State) : State :=
  {s with
    pc := s.pc + 4
    regs := fun i => if i = 30 then s.pc + 4 else s.regs i}

private theorem entry (s : State) (image : Mixed.loaded s.code s.pc wrapper) :
    Extra.run 2 s = some (Compiled.save s) := by
  let p := exec s (.stp 29 30 31 3 126)
  refine (follow (s := s) 1 image.1 (decode_stp_pre 29 30 31 (-2) (Or.inl rfl))).trans ?_
  exact (follow (s := p) 0 image.2.1 (decode_mov_sp 29 31)).trans rfl

private theorem body (s : State)
    (image : Mixed.loaded s.code s.pc [blr 16, mov_sp 31 29, ldp_post 29 30 31 2, RET])
    (leaf : s.code (s.regs 16).toNat = some RET)
    (target : (s.regs 16).toNat < Mixed.limit)
    (resume : (s.pc + 4).toNat < Mixed.limit) :
    Extra.run 5 s = some (Compiled.restore (back s)) := by
  have call : Extra.run 2 s = some (back s) :=
    Indirect.blr_ret s 16 target resume image.1 leaf
  exact (append 3 call).trans (epilogue (back s) image.2)

private theorem save_other (s : State) (i : Fin 32) (ne : i ≠ 29) :
    (Compiled.save s).regs i = s.regs i := by
  simp +ground only [Compiled.save, exec, writeRegSP, writeReg, nextPc, if_true, if_false,
    Bool.false_eq_true, if_neg ne]
  all_goals rfl

private theorem preserved (s : State) :
    (back s).regs 29 = s.regs 29 ∧ (back s).mem = s.mem ∧
    (back s).code = s.code ∧ (back s).flags = s.flags := ⟨rfl, rfl, rfl, rfl⟩

theorem wrapper_correct (s : State) (image : Mixed.loaded s.code s.pc wrapper)
    (leaf : s.code (s.regs 16).toNat = some RET)
    (target : (s.regs 16).toNat < Mixed.limit)
    (resume : (s.pc + 4 + 4 + 4).toNat < Mixed.limit)
    (link : (s.regs 30).toNat < Mixed.limit)
    (lo : s.sp.toNat < Mixed.limit) (space : 16 ≤ s.sp.toNat) :
    ∃ t, Extra.run 7 s = some t ∧ t.pc = s.regs 30 ∧ t.regs = s.regs ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.code = s.code ∧
      ∀ a, a < s.sp.toNat - 16 ∨ s.sp.toNat ≤ a → t.mem a = s.mem a := by
  let t := Compiled.save s
  have code : t.code = s.code := (save_state s).1
  have atPC : t.pc = s.pc + 4 + 4 := rfl
  have x16 : t.regs 16 = s.regs 16 := save_other s 16 (by decide)
  have ran : Extra.run 5 t = some (Compiled.restore (back t)) := by
    apply body
    · rw [code, atPC]; exact image.2.2
    · rw [code, x16]; exact leaf
    · rw [x16]; exact target
    · rw [atPC]; exact resume
  have saved := Compiled.saved s lo space
  have keep := preserved t
  have restored := Compiled.restored s (back t) lo space link (keep.1.trans saved.2.1) keep.2.1
  have state := restore_state (back t)
  refine ⟨Compiled.restore (back t), (append 5 (entry s image)).trans ran, restored.2.1, ?_,
    restored.1, state.2.1.trans (keep.2.2.2.trans (save_state s).2),
    state.1.trans (keep.2.2.1.trans code), ?_⟩
  · funext i
    by_cases a : i = 29
    · subst i; exact restored.2.2.1
    by_cases b : i = 30
    · subst i; exact restored.2.2.2
    exact (Compiled.other _ i a b).trans ((if_neg b).trans (save_other s i a))
  · intro a h
    exact (congrFun (state.2.2.trans keep.2.1) a).trans (saved.2.2 a h)

end Backend.CallFrame
