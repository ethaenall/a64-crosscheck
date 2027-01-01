-- SPDX-License-Identifier: Apache-2.0
import Compiled.Pair

/-! The Rattle frame pointer prologue and epilogue. The body may move SP,
clobber LR and use the memory below FP. Reuse the model's pair-load/store
proofs by projecting away the call and arithmetic in Mixed.Frame. -/

namespace Compiled
open A64 Compiled.Pair

def save (s : State) : State :=
  exec (exec s (.stp 29 30 31 3 126)) (.addImm 29 31 0)

def restore (t : State) : State :=
  exec (exec (exec t (.addImm 31 29 0)) (.ldp 29 30 31 1 2)) (.ret 30)

private theorem branch (v : State) :
    v.sp = (exec v (.bl 4)).sp ∧ v.regs 29 = (exec v (.bl 4)).regs 29 ∧
    v.mem = (exec v (.bl 4)).mem := ⟨rfl, rfl, rfl⟩

-- These compiler proofs pin the original models without alignment checks. A change
-- to an aligned-cell model must fail here until the frame proof is ported.
private theorem pinnedStack (sp : Word) : Mixed.StackOK sp := True.intro

private theorem savedMem (s : State) (lo : s.sp.toNat < Mixed.limit)
    (space : 16 ≤ s.sp.toNat) : (save s).mem = (Mixed.enter s).mem :=
  (branch (save s)).2.2.trans (congrArg State.mem (Mixed.push s lo space (pinnedStack s.sp)))

theorem saved (s : State) (lo : s.sp.toNat < Mixed.limit) (space : 16 ≤ s.sp.toNat) :
    (save s).sp = s.sp - 16 ∧ (save s).regs 29 = s.sp - 16 ∧
    ∀ a : Nat, a < s.sp.toNat - 16 ∨ s.sp.toNat ≤ a → (save s).mem a = s.mem a := by
  have push : exec (save s) (.bl 4) = Mixed.enter s := Mixed.push s lo space (pinnedStack s.sp)
  have h := branch (save s)
  rw [push] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [savedMem s lo space]
  let u := Mixed.enter s
  let v := {u with pc := u.regs 30}
  have sub : Mixed.Returns u v (u.regs 0) u.flags 0 :=
    ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  exact (Mixed.frame s v _ _ 0 space sub).mem

private def recovered (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = s.regs 30 ∧ t.regs 29 = s.regs 29 ∧ t.regs 30 = s.regs 30

/-- LDP followed by RET needs only SP and memory to recover the caller. -/
private theorem reload (s u v : State) (sp : u.sp = v.sp) (mem : u.mem = v.mem)
    (h : recovered s (exec (exec v (.ldp 29 30 31 1 2)) (.ret 30))) :
    recovered s (exec (exec u (.ldp 29 30 31 1 2)) (.ret 30)) := by
  cases u; cases v
  dsimp only at sp mem
  subst_vars
  exact h

theorem restoredAbove (s t : State) (lo : s.sp.toNat < Mixed.limit)
    (space : 16 ≤ s.sp.toNat) (link : (s.regs 30).toNat < Mixed.limit)
    (fp : t.regs 29 = s.sp - 16)
    (mem : ∀ a : Nat, s.sp.toNat - 16 ≤ a → t.mem a = (save s).mem a) :
    (restore t).sp = s.sp ∧ (restore t).pc = s.regs 30 ∧
    (restore t).regs 29 = s.regs 29 ∧ (restore t).regs 30 = s.regs 30 := by
  let u := Mixed.enter s
  let v := {u with pc := u.regs 30, mem := t.mem}
  have addr : u.sp.toNat = s.sp.toNat - 16 := by
    change (s.sp - 16).toNat = _
    rw [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
  have sub : Mixed.Returns u v (u.regs 0) u.flags (s.sp.toNat - 16) := by
    refine ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro a ha
    exact (mem a (by omega)).trans (congrFun (savedMem s lo space) a)
  have frame := Mixed.frame s v _ _ _ (by omega) sub
  have pop := Mixed.pop v (show u.sp.toNat < Mixed.limit by omega) (by rw [frame.pc]; exact link)
    (pinnedStack v.sp)
  apply reload s (exec t (.addImm 31 29 0)) (exec v (.addReg 0 0 1 0)) _ rfl
  · rw [pop]
    exact ⟨frame.sp, frame.pc, frame.other 29 (by decide), frame.other 30 (by decide)⟩
  · change t.regs 29 + 0 = s.sp - 16
    exact (BitVec.add_zero _).trans fp

theorem restored (s t : State) (lo : s.sp.toNat < Mixed.limit)
    (space : 16 ≤ s.sp.toNat) (link : (s.regs 30).toNat < Mixed.limit)
    (fp : t.regs 29 = s.sp - 16) (mem : t.mem = (save s).mem) :
    (restore t).sp = s.sp ∧ (restore t).pc = s.regs 30 ∧
    (restore t).regs 29 = s.regs 29 ∧ (restore t).regs 30 = s.regs 30 :=
  restoredAbove s t lo space link fp (fun a _ => congrFun mem a)

theorem other (t : State) (i : Fin 32) (h : i ≠ 29) (k : i ≠ 30) :
    (restore t).regs i = t.regs i := by
  change (if i = 30 then (restore t).regs 30 else
          if i = 29 then (restore t).regs 29 else t.regs i) = _
  rw [if_neg k, if_neg h]

/- The two non-writeback spills are FP-24 (x19,x20) and FP-40 (x21,x22).
The 8 bytes immediately below FP are padding. -/
def enter (s : State) : State :=
  exec (exec (exec (save s) (.subImm 31 31 176)) (.stp 19 20 29 2 125)) (.stp 21 22 29 2 123)

private def loads (t : State) : State :=
  exec (exec t (.ldp 19 20 29 2 125)) (.ldp 21 22 29 2 123)

def leave (t : State) : State := restore (loads t)

private theorem slots (sp : Word) (lo : sp.toNat < Mixed.limit) (space : 56 ≤ sp.toNat) :
    (slot (sp - 16) 125).toNat + 40 = sp.toNat ∧
    (slot (sp - 16) 123).toNat + 56 = sp.toNat := by
  have fp : (sp - 16).toNat + 16 = sp.toNat := by
    rw [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
  have bounds : (sp - 16 + pairOffset 125).toNat + 40 = sp.toNat ∧
      (sp - 16 + pairOffset 123).toNat + 56 = sp.toNat := by
    constructor
    · rw [BitVec.toNat_add, show (pairOffset 125).toNat = 2^64 - 24 from rfl]; omega
    · rw [BitVec.toNat_add, show (pairOffset 123).toNat = 2^64 - 40 from rfl]; omega
  rw [slotLow _ 125 (by omega), slotLow _ 123 (by omega)]
  exact bounds

private def stores (s : State) (fp : Word) : State :=
  writePair (writePair (save s) (slot fp 125) (s.regs 19) (s.regs 20))
    (slot fp 123) (s.regs 21) (s.regs 22)

private theorem spillMem (v : State) :
    (exec (exec (exec v (.subImm 31 31 176)) (.stp 19 20 29 2 125)) (.stp 21 22 29 2 123)).mem =
      (writePair (writePair v (slot (v.regs 29) 125) (v.regs 19) (v.regs 20))
        (slot (v.regs 29) 123) (v.regs 21) (v.regs 22)).mem := by
  simp only [exec, readReg, readRegSP, nextPc, writeRegSP, slot, writePair,
    show ((31 : Fin 32).val == 31) = true from rfl,
    show ((29 : Fin 32).val == 31) = false from rfl,
    show ((19 : Fin 32).val == 31) = false from rfl,
    show ((20 : Fin 32).val == 31) = false from rfl,
    show ((21 : Fin 32).val == 31) = false from rfl,
    show ((22 : Fin 32).val == 31) = false from rfl,
    show ((2 : Fin 4).val == 2) = true from rfl,
    show ((2 : Fin 4).val == 1) = false from rfl,
    Bool.false_eq_true, if_true, if_false]
  rfl

private theorem stored (s : State) (lo : s.sp.toNat < Mixed.limit) (space : 56 ≤ s.sp.toNat) :
    (enter s).mem = (stores s (s.sp - 16)).mem := by
  rw [enter, spillMem, ← (saved s lo (by omega)).2.1]
  rfl

private theorem spillOutside (s : State) (lo : s.sp.toNat < Mixed.limit)
    (space : 56 ≤ s.sp.toNat) (a : Nat) (ha : a < s.sp.toNat - 56 ∨ s.sp.toNat - 24 ≤ a) :
    (enter s).mem a = (save s).mem a := by
  have bounds := slots s.sp lo space
  rw [stored s lo space, stores, apart _ _ _ _ a (by omega) (by omega),
      apart _ _ _ _ a (by omega) (by omega)]

theorem outside (s : State) (lo : s.sp.toNat < Mixed.limit) (space : 56 ≤ s.sp.toNat)
    (a : Nat) (ha : a < s.sp.toNat - 56 ∨ s.sp.toNat ≤ a) :
    (enter s).mem a = s.mem a :=
  (spillOutside s lo space a (by omega)).trans ((saved s lo (by omega)).2.2 a (by omega))

private theorem sameRead (s t : State) (mem : s.mem = t.mem) (a : Word) :
    read s a = read t a := by
  cases s; cases t
  dsimp only at mem
  subst_vars
  rfl

private theorem loaded (s t : State) (lo : s.sp.toNat < Mixed.limit) (space : 56 ≤ s.sp.toNat)
    (fp : t.regs 29 = s.sp - 16) (mem : t.mem = (enter s).mem) :
    (loads t).regs 19 = s.regs 19 ∧ (loads t).regs 20 = s.regs 20 ∧
    (loads t).regs 21 = s.regs 21 ∧ (loads t).regs 22 = s.regs 22 := by
  have result :
      (loads t).regs 19 = read t (slot (t.regs 29) 125) ∧
      (loads t).regs 20 = read t (slot (t.regs 29) 125 + 8) ∧
      (loads t).regs 21 = read t (slot (t.regs 29) 123) ∧
      (loads t).regs 22 = read t (slot (t.regs 29) 123 + 8) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d⟩ := result
  have eq := sameRead t _ (mem.trans (stored s lo space))
  have bounds := slots s.sp lo space
  have off : (slot (s.sp - 16) 125 + 8).toNat = (slot (s.sp - 16) 125).toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  rw [a, b, c, d, fp, eq, eq, eq, eq, stores,
      pairAfter _ (slot (s.sp - 16) 123) _ _ (slot (s.sp - 16) 125) (by omega) (by omega),
      pairAfter _ (slot (s.sp - 16) 123) _ _ (slot (s.sp - 16) 125 + 8) (by omega) (by omega)]
  have first := pairRead (save s) (slot (s.sp - 16) 125) (s.regs 19) (s.regs 20) (by omega)
  exact ⟨first.1, first.2, pairRead _ _ _ _ (by omega)⟩

theorem returned (s t : State) (lo : s.sp.toNat < Mixed.limit) (space : 56 ≤ s.sp.toNat)
    (link : (s.regs 30).toNat < Mixed.limit)
    (fp : t.regs 29 = s.sp - 16) (mem : t.mem = (enter s).mem) :
    (leave t).sp = s.sp ∧ (leave t).pc = s.regs 30 ∧
    (leave t).regs 29 = s.regs 29 ∧ (leave t).regs 30 = s.regs 30 ∧
    (leave t).regs 19 = s.regs 19 ∧ (leave t).regs 20 = s.regs 20 ∧
    (leave t).regs 21 = s.regs 21 ∧ (leave t).regs 22 = s.regs 22 := by
  have agree (a : Nat) (ha : s.sp.toNat - 16 ≤ a) : (loads t).mem a = (save s).mem a :=
    (congrFun mem a).trans (spillOutside s lo space a (by omega))
  obtain ⟨sp, pc, x29, x30⟩ := restoredAbove s (loads t) lo (by omega) link fp agree
  refine ⟨sp, pc, x29, x30, ?_⟩
  unfold leave
  rw [other _ 19 (by decide) (by decide), other _ 20 (by decide) (by decide),
      other _ 21 (by decide) (by decide), other _ 22 (by decide) (by decide)]
  exact loaded s t lo space fp mem

theorem untouched (t : State) (i : Fin 32) (p : i ≠ 19) (q : i ≠ 20)
    (r : i ≠ 21) (u : i ≠ 22) (h : i ≠ 29) (k : i ≠ 30) :
    (leave t).regs i = t.regs i := by
  rw [leave, other _ i h k]
  change (if i = 22 then (loads t).regs 22 else if i = 21 then (loads t).regs 21 else
          if i = 20 then (loads t).regs 20 else if i = 19 then (loads t).regs 19 else
          t.regs i) = _
  rw [if_neg u, if_neg r, if_neg q, if_neg p]

/-- Smaller frame used by both unsigned comparisons. Only X19/X20
are spilled below the frame pointer. -/
def spillOne (s : State) := exec (exec (save s) (.subImm 31 31 176)) (.stp 19 20 29 2 125)

def popOne (t : State) := exec t (.ldp 19 20 29 2 125)

theorem returned_one (s t : State) (lo : s.sp.toNat < Mixed.limit) (space : 56 ≤ s.sp.toNat)
    (link : (s.regs 30).toNat < Mixed.limit)
    (fp : t.regs 29 = s.sp - 16) (mem : t.mem = (spillOne s).mem) :
    let u := restore (popOne t)
    u.sp = s.sp ∧ u.pc = s.regs 30 ∧ u.regs 29 = s.regs 29 ∧ u.regs 30 = s.regs 30 ∧
    u.regs 19 = s.regs 19 ∧ u.regs 20 = s.regs 20 ∧
    (∀ i, i ≠ 19 → i ≠ 20 → i ≠ 29 → i ≠ 30 → u.regs i = t.regs i) ∧
    ∀ j : Nat, j < s.sp.toNat - 40 ∨ s.sp.toNat ≤ j → u.mem j = s.mem j := by
  have bounds := (slots s.sp lo space).1
  have back := pairRead (save s) (slot (s.sp - 16) 125) (s.regs 19) (s.regs 20) (by omega)
  have m : t.mem = (writePair (save s) (slot (s.sp - 16) 125) (s.regs 19) (s.regs 20)).mem := by
    have first (v : State) :
        (exec (exec v (.subImm 31 31 176)) (.stp 19 20 29 2 125)).mem =
        (writePair v (slot (v.regs 29) 125) (v.regs 19) (v.regs 20)).mem := by
      simp only [exec, readReg, readRegSP, nextPc, writeRegSP, slot, writePair,
        show ((31 : Fin 32).val == 31) = true from rfl,
        show ((29 : Fin 32).val == 31) = false from rfl,
        show ((19 : Fin 32).val == 31) = false from rfl,
        show ((20 : Fin 32).val == 31) = false from rfl,
        show ((2 : Fin 4).val == 2) = true from rfl,
        show ((2 : Fin 4).val == 1) = false from rfl,
        Bool.false_eq_true, if_true, if_false]
      rfl
    rw [mem, spillOne, first, (saved s lo (by omega)).2.1]
    rfl
  have outsidePair (j : Nat) (hj : j < s.sp.toNat - 40 ∨ s.sp.toNat - 24 ≤ j) :
      t.mem j = (save s).mem j := by
    rw [m, apart _ _ _ _ _ (by omega) (by omega)]
  obtain ⟨sp, pc, fp', lr⟩ := restoredAbove s (popOne t) lo (by omega) link fp
    (fun j h => outsidePair j (by omega))
  refine ⟨sp,pc,fp',lr,?_,?_,?_,?_⟩
  · rw [other _ 19 (by decide) (by decide)]
    change read t (slot (t.regs 29) 125) = _
    rw [fp, sameRead _ _ m]
    exact back.1
  · rw [other _ 20 (by decide) (by decide)]
    change read t (slot (t.regs 29) 125 + 8) = _
    rw [fp, sameRead _ _ m]
    exact back.2
  · intro i p q h k
    rw [other _ i h k]
    change (if i = 20 then _ else if i = 19 then _ else t.regs i) = _
    rw [if_neg q, if_neg p]
  · intro j hj
    exact (outsidePair j (by omega)).trans ((saved s lo (by omega)).2.2 j (by omega))

end Compiled
