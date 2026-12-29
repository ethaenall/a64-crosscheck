-- SPDX-License-Identifier: Apache-2.0
import Backend.Indirect
import Backend.Branches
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

private theorem entry (s : State) (image : Mixed.loaded s.code s.pc
    [stp_pre 29 30 31 (-2), mov_sp 29 31]) :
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
  refine ⟨Compiled.restore (back t), (append 5 (entry s ⟨image.1, image.2.1, trivial⟩)).trans ran, restored.2.1, ?_,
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


/-- Each block saves FP/LR, calls the next block with an arbitrary signed
BL displacement, and restores and returns. The terminal block is a RET. -/
def linked (code : Nat → Option (BitVec 32)) : Word → List Word → Prop
  | pc, [] => code pc.toNat = some RET
  | pc, d :: ds =>
    Mixed.loaded code pc [stp_pre 29 30 31 (-2), mov_sp 29 31, bl_rel d,
      mov_sp 31 29, ldp_post 29 30 31 2, RET] ∧
    Branches.Fits26 d ∧ (pc + 4 + 4 + 4).toNat < Mixed.limit ∧
    linked code (pc + 4 + 4 + d * 4) ds

private def called (s : State) (d : Word) : State :=
  {back s with pc := s.pc + d * 4}

theorem aligned_save (s : State) (lo : s.sp.toNat < Mixed.limit)
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    (Compiled.save s).sp.toNat = s.sp.toNat - 16 ∧
    (Compiled.save s).sp.toNat % 16 = 0 := by
  rw [(Compiled.saved s lo space).1, BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]
  constructor <;> omega

private theorem call_state (s : State) (d : Word) :
    let t := called s d
    t.sp = s.sp ∧ t.code = s.code ∧ t.flags = s.flags ∧ t.mem = s.mem ∧
    t.pc = s.pc + d * 4 ∧ t.regs 30 = s.pc + 4 ∧
    ∀ i, i ≠ 30 → t.regs i = s.regs i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => if_neg h⟩

/-- Any finite nesting depth. The deeper call can overwrite the entire
space below this frame. Only the area at and above FP is needed to pop. -/
theorem nested (ds : List Word) (s : State) (image : linked s.code s.pc ds)
    (link : (s.regs 30).toNat < Mixed.limit) (lo : s.sp.toNat < Mixed.limit)
    (space : ds.length * 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t, Extra.run (ds.length * 6 + 1) s = some t ∧ t.pc = s.regs 30 ∧
      t.regs = s.regs ∧ t.sp = s.sp ∧ t.flags = s.flags ∧ t.code = s.code ∧
      ∀ a, a < s.sp.toNat - ds.length * 16 ∨ s.sp.toNat ≤ a → t.mem a = s.mem a := by
  induction ds generalizing s with
  | nil =>
    have h : A64.step s = some {s with pc := s.regs 30} := by
      simp only [linked] at image
      simp only [A64.step, image, decode_RET, Mixed.ret s link]
    refine ⟨{s with pc := s.regs 30}, ?_,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    change Extra.run 1 s = _
    rw [Extra.run, Extra.step_of_shared h]
    rfl
  | cons d ds ih =>
    rw [linked] at image
    obtain ⟨loaded, fit, resume, tail⟩ := image
    rw [List.length_cons] at space ⊢
    let u := Compiled.save s
    let v := called u d
    have code : u.code = s.code := (save_state s).1
    have pc : u.pc = s.pc + 4 + 4 := rfl
    have call : A64.step u = some v :=
      Branches.step_bl_rel u d fit (by rw [code, pc]; exact loaded.2.2.1)
    have first : Extra.run 3 s = some v := by
      rw [append 1 (entry s ⟨loaded.1, loaded.2.1, trivial⟩)]
      rw [Extra.run, Extra.step_of_shared call]
      rfl
    have addr := aligned_save s lo (by omega) aligned
    obtain ⟨sp, vc, vf, vm, vp, vl, vr⟩ := call_state u d
    rw [← sp] at addr
    change v.sp.toNat = s.sp.toNat - 16 ∧ v.sp.toNat % 16 = 0 at addr
    have sub : linked v.code v.pc ds := by
      rw [vc, vp, code, pc]; exact tail
    have lr : v.regs 30 = s.pc + 4 + 4 + 4 := by rw [vl, pc]
    obtain ⟨t, ran, atReturn, regs, _, flags, same, keep⟩ :=
      ih v sub (by rw [lr]; exact resume) (by omega) (by omega) addr.2
    have sameCode : t.code = s.code := same.trans (vc.trans code)
    have last := epilogue t (by rw [sameCode, atReturn, lr]; exact loaded.2.2.2)
    have saved := Compiled.saved s lo (by omega)
    rw [vm] at keep
    have restored := Compiled.restoredAbove s t lo (by omega) link
      ((congrFun regs 29).trans ((vr 29 (by decide)).trans saved.2.1)) (fun a h => keep a (by omega))
    have state := restore_state t
    refine ⟨Compiled.restore t, ?_, restored.2.1, ?_, restored.1,
      state.2.1.trans (flags.trans (vf.trans (save_state s).2)), state.1.trans sameCode, ?_⟩
    · rw [show (ds.length + 1) * 6 + 1 = 3 + ((ds.length * 6 + 1) + 3) by omega,
        append _ first, append 3 ran]
      exact last
    · funext i
      by_cases a : i = 29
      · subst i; exact restored.2.2.1
      by_cases b : i = 30
      · subst i; exact restored.2.2.2
      rw [Compiled.other _ i a b, regs]
      exact (vr i b).trans (save_other s i a)
    · intro a h
      rw [state.2.2, keep a (by omega)]
      exact saved.2.2 a (by omega)

end Backend.CallFrame
