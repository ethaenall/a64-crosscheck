-- SPDX-License-Identifier: Apache-2.0
import Compiled.Caller
import Compiled.Stack
import Mixed.Correct

namespace Compiled
open A64 Pair
open Mixed (run)

-- The two emitted functions differ in the register used on each arm
-- and in the register copied to X0 after the join.
def choiceWords (large : Bool) : Array (BitVec 32) := #[
  0xd10303e9, 0xeb1c013f, 0x54000042, 0x17fffec7,
  0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
  0xaa0003f3, 0xaa0103f4, 0xeb01001f, 0x54000062,
  if large then 0xaa1403e9 else 0xaa1303e9, 0x14000003,
  if large then 0xaa1303e9 else 0xaa1403e9,
  if large then 0xaa1303f4 else 0xaa1403f3,
  if large then 0xaa1403e0 else 0xaa1303e0,
  0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0]

def choiceMain (large : Bool) : Array (BitVec 32) :=
  if large then ((mainWords.set! 8 0xd28007a0).set! 9 0xd2800261).set! 11 0xd28007a1
  else mainWords.set! 11 0xd2800261

def ChoiceLoaded (large : Bool) (s : State) : Prop :=
  ∀ i : Fin 21, s.code (s.pc + BitVec.ofNat 64 (4*i.val)).toNat = (choiceWords large)[i.val]?

private theorem word {s t : State} {b : Bool} (image : ChoiceLoaded b s)
    (k : Fin 21) (i : Instr) (enc : (choiceWords b)[k.val]? = some (encode i))
    (dec : decode (encode i) = some i) (same : t.code = s.code)
    (loc : t.pc = s.pc + BitVec.ofNat 64 (4*k.val)) (n : Nat) :
    run (n+1) t = run n (exec t i) :=
  Mixed.fetch (by rw [same, loc, image k, enc]) dec n

private def straight : Instr → Bool
  | .subImm .. | .subsReg .. | .stp .. | .addImm .. | .orrReg .. | .ldp .. => true
  | _ => false

private theorem advance (s : State) (i : Instr) (h : straight i = true) :
    (exec s i).pc = s.pc + 4 := by
  have reg (u : State) (r : Fin 32) (v : Word) : (writeReg u r v).pc = u.pc := by
    unfold writeReg; split <;> rfl
  have sp (u : State) (r : Fin 32) (v : Word) : (writeRegSP u r v).pc = u.pc := by
    unfold writeRegSP; split
    · rfl
    · exact reg u r v
  cases i <;> first | contradiction | simp only [exec, reg, sp, nextPc]
  all_goals first | rfl | (split <;> first | rfl | (simp only [reg, sp] <;> rfl))

private theorem movePc (s : State) (d n : Fin 32) :
    (exec s (.orrReg d 31 n 0)).pc = s.pc + 4 := advance s _ rfl

local macro "takeWord " h:ident b:ident k:num i:term : tactic =>
  `(tactic| (
    refine (word $h $k $i (by first | decide | (cases $b:ident <;> decide)) (by first | decide | (cases $b:ident <;> decide)) ?_ ?_ _).trans ?_
    · first | assumption | rfl | (cases $b:ident <;> rfl)
    · (try simp (disch := decide) only [movePc, advance, BitVec.add_assoc, *]) <;> rfl
  ))

private def checked (s : State) := exec (exec s (.subImm 9 31 192)) (.subsReg 31 9 28 0)
private def ready (s : State) := {checked s with pc := s.pc + 16}
private def cmp (s : State) := exec (exec (exec (spillOne (ready s)) (.orrReg 19 31 0 0))
    (.orrReg 20 31 1 0)) (.subsReg 31 0 1 0)

private theorem prologue (s : State) (b : Bool) (image : ChoiceLoaded b s)
    (room : (s.regs 28).toNat + 192 ≤ s.sp.toNat) (n : Nat) :
    run (n+11) s = run n (exec (cmp s) (.bCond 2 3)) := by
  have pass : exec (checked s) (.bCond 2 2) = ready s := by
    have enough : (s.regs 28).toNat ≤ (s.sp - 192).toNat := by
      rw [BitVec.toNat_sub, show (192 : Word).toNat = 192 from rfl]; omega
    have good : condHolds (checked s).flags 2 = true := by
      change condHolds (addFlags (s.sp - 192) (~~~(s.regs 28 <<< 0)) 1) 2 = _
      rw [BitVec.shiftLeft_zero, Mixed.minus_correct, Mixed.cmp_cs, decide_eq_true enough]
    rw [exec, good, if_pos rfl]
    change {checked s with pc := s.pc + 4 + 4 + 8} = _
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine (word image 0 (.subImm 9 31 192) (by cases b <;> decide) (by decide)
    rfl (BitVec.add_zero _).symm _).trans ?_
  takeWord image b 1 (.subsReg 31 9 28 0)
  takeWord image b 2 (.bCond 2 2)
  change run (n+8) (exec (checked s) (.bCond 2 2)) = _
  rw [pass]
  have loc : (ready s).pc = s.pc + 16 := rfl
  takeWord image b 4 (.stp 29 30 31 3 126)
  takeWord image b 5 (.addImm 29 31 0)
  takeWord image b 6 (.subImm 31 31 176)
  takeWord image b 7 (.stp 19 20 29 2 125)
  takeWord image b 8 (.orrReg 19 31 0 0)
  takeWord image b 9 (.orrReg 20 31 1 0)
  takeWord image b 10 (.subsReg 31 0 1 0)
  takeWord image b 11 (.bCond 2 3)
  rfl

private def a (b : Bool) : Fin 32 := if b then 20 else 19
private def z (b : Bool) : Fin 32 := if b then 19 else 20
private def atOffset (s : State) (k : Word) := {cmp s with pc := s.pc + k}
private def arm (s : State) (b lt : Bool) :=
  let u := if lt then exec (exec (atOffset s 48) (.orrReg 9 31 (a b) 0)) (.b 3)
           else exec (exec (atOffset s 56) (.orrReg 9 31 (z b) 0)) (.orrReg (a b) 31 (z b) 0)
  exec u (.orrReg 0 31 (a b) 0)

private theorem armFlags (s : State) (pc : Word) (b lt : Bool) :
    let u := if lt then exec (exec {s with pc := pc + 48} (.orrReg 9 31 (a b) 0)) (.b 3)
             else exec (exec {s with pc := pc + 56} (.orrReg 9 31 (z b) 0)) (.orrReg (a b) 31 (z b) 0)
    (exec u (.orrReg 0 31 (a b) 0)).flags = s.flags := by
  cases b <;> cases lt <;> rfl

private theorem arms (s : State) (b : Bool) (image : ChoiceLoaded b s) (n : Nat) :
    run (n+3) (exec (cmp s) (.bCond 2 3)) =
      run n (arm s b (decide ((s.regs 0).toNat < (s.regs 1).toNat))) := by
  have c : condHolds (cmp s).flags 2 = decide ((s.regs 1).toNat ≤ (s.regs 0).toNat) := by
    change condHolds (addFlags (s.regs 0) (~~~(s.regs 1 <<< 0)) 1) 2 = _
    rw [BitVec.shiftLeft_zero, Mixed.minus_correct, Mixed.cmp_cs]
  have pc : (cmp s).pc = s.pc + 44 := by
    have loc : (ready s).pc = s.pc + 16 := rfl
    simp (disch := decide) only [cmp, spillOne, save, advance, loc, BitVec.add_assoc]; rfl
  by_cases h : (s.regs 0).toNat < (s.regs 1).toNat
  · have fall : exec (cmp s) (.bCond 2 3) = atOffset s 48 := by
      rw [exec, c, if_neg (by simp [h]), nextPc, pc, BitVec.add_assoc]; rfl
    rw [fall, decide_eq_true h]
    have loc : (atOffset s 48).pc = s.pc + 48 := rfl
    have jump (t : State) : (exec t (.b 3)).pc = t.pc + 12 := rfl
    takeWord image b 12 (.orrReg 9 31 (a b) 0)
    takeWord image b 13 (.b 3)
    takeWord image b 16 (.orrReg 0 31 (a b) 0)
    rfl
  · have taken : exec (cmp s) (.bCond 2 3) = atOffset s 56 := by
      rw [exec, c, if_pos (decide_eq_true (Nat.le_of_not_gt h)), pc, branchTarget19,
        BitVec.add_assoc]; rfl
    rw [taken, decide_eq_false h]
    have loc : (atOffset s 56).pc = s.pc + 56 := rfl
    takeWord image b 14 (.orrReg 9 31 (z b) 0)
    takeWord image b 15 (.orrReg (a b) 31 (z b) 0)
    takeWord image b 16 (.orrReg 0 31 (a b) 0)
    rfl

private theorem finish (s t : State) (b : Bool) (image : ChoiceLoaded b s)
    (same : t.code = s.code) (loc : t.pc = s.pc + 68) :
    Mixed.Finishes 4 t (restore (popOne t)) := by
  let u := exec (exec (popOne t) (.addImm 31 29 0)) (.ldp 29 30 31 1 2)
  have first : run 3 t = some u := by
    takeWord image b 17 (.ldp 19 20 29 2 125)
    takeWord image b 18 (.addImm 31 29 0)
    takeWord image b 19 (.ldp 29 30 31 1 2)
    rfl
  have last : u.code u.pc.toNat = some (encode (.ret 30)) := by
    have pc : u.pc = s.pc + 80 := by
      simp (disch := decide) only [u, popOne, advance, loc, BitVec.add_assoc]; rfl
    rw [pc, show u.code = s.code from same]
    refine (image 20).trans ?_
    cases b <;> rfl
  refine ⟨?_, by decide, u, first, last⟩
  rw [Mixed.appendRun 3 1, first]
  change run 1 u = _
  rw [Mixed.fetch last (by decide)]
  rfl

def selectValue (b : Bool) (x y : Word) : Nat :=
  if b then max x.toNat y.toNat else min x.toNat y.toNat

structure ChoiceReturns (b : Bool) (s t : State) : Prop where
  value : (t.regs 0).toNat = selectValue b (s.regs 0) (s.regs 1)
  pc : t.pc = s.regs 30
  sp : t.sp = s.sp
  kept : ∀ i, i ≠ 0 → i ≠ 9 → t.regs i = s.regs i
  flags : t.flags = Mixed.minusFlags (s.regs 0) (s.regs 1)
  mem : ∀ j : Nat, j < s.sp.toNat - 40 ∨ s.sp.toNat ≤ j → t.mem j = s.mem j
  code : t.code = s.code

private theorem arm_value (s : State) (b : Bool) :
    let x := s.regs 0
    let y := s.regs 1
    ((arm s b (decide (x.toNat < y.toNat))).regs 0).toNat = selectValue b x y := by
  let mov := fun v : Word => 0 ||| (v <<< 0)
  have idm (v : Word) : mov v = v := by simp [mov]
  dsimp only
  by_cases h : (s.regs 0).toNat < (s.regs 1).toNat
  · rw [decide_eq_true h]
    cases b
    · change (mov (mov (s.regs 0))).toNat = min _ _
      rw [idm, idm, Nat.min_eq_left (Nat.le_of_lt h)]
    · change (mov (mov (s.regs 1))).toNat = max _ _
      rw [idm, idm, Nat.max_eq_right (Nat.le_of_lt h)]
  · rw [decide_eq_false h]
    cases b
    · change (mov (mov (mov (s.regs 1)))).toNat = min _ _
      rw [idm, idm, idm, Nat.min_eq_right (Nat.le_of_not_gt h)]
    · change (mov (mov (mov (s.regs 0)))).toNat = max _ _
      rw [idm, idm, idm, Nat.max_eq_left (Nat.le_of_not_gt h)]

private theorem arm_keep (s : State) (b lt : Bool) (i : Fin 32)
    (p : i ≠ 0) (q : i ≠ 9) (r : i ≠ 19) (u : i ≠ 20) :
    (arm s b lt).regs i = (spillOne (ready s)).regs i := by
  cases b <;> cases lt
  all_goals
    first
    | change (if i = 0 then _ else if i = 9 then _ else if i = 20 then _ else
        if i = 19 then _ else (spillOne (ready s)).regs i) = _
    | change (if i = 0 then _ else if i = 19 then _ else if i = 9 then _ else if i = 20 then _ else
        if i = 19 then _ else (spillOne (ready s)).regs i) = _
    | change (if i = 0 then _ else if i = 20 then _ else if i = 9 then _ else if i = 20 then _ else
        if i = 19 then _ else (spillOne (ready s)).regs i) = _
  all_goals simp only [if_neg p, if_neg q, if_neg r, if_neg u]

private theorem arm_preserves (s : State) (b lt : Bool) (i : Fin 32)
    (p : i ≠ 0) (q : i ≠ 9) (r : i ≠ 19) (u : i ≠ 20) (h : i ≠ 29) :
    (arm s b lt).regs i = s.regs i := by
  rw [arm_keep s b lt i p q r u]
  change (if i = 29 then _ else if i = 9 then _ else s.regs i) = _
  rw [if_neg h, if_neg q]

private theorem arrive (s : State) (b lt : Bool) :
    (arm s b lt).pc = s.pc + 68 := by
  have loc (k : Word) : (atOffset s k).pc = s.pc + k := rfl
  have jump (t : State) : (exec t (.b 3)).pc = t.pc + 12 := rfl
  cases lt <;> simp only [arm, if_true, if_false, Bool.false_eq_true, movePc,
    jump, loc, BitVec.add_assoc] <;> rfl

private theorem complete (b : Bool) (s t : State) (image : ChoiceLoaded b s)
    (lo : s.sp.toNat < Mixed.limit) (link : (s.regs 30).toNat < Mixed.limit)
    (room : (s.regs 28).toNat + 192 ≤ s.sp.toNat)
    (n : Nat) (path : ∀ m, run (m+n) s = run m t)
    (loc : t.pc = s.pc + 68) (same : t.code = s.code)
    (mem : t.mem = (spillOne (ready s)).mem)
    (ptr : t.regs 29 = (save (ready s)).regs 29)
    (keep : ∀ i, i ≠ 0 → i ≠ 9 → i ≠ 19 → i ≠ 20 → i ≠ 29 → t.regs i = s.regs i)
    (flags : t.flags = (cmp s).flags)
    (value : (t.regs 0).toNat = selectValue b (s.regs 0) (s.regs 1)) :
    ∃ u, Mixed.Finishes (4+n) s u ∧ ChoiceReturns b s u := by
  have size : 56 ≤ (ready s).sp.toNat := by change 56 ≤ s.sp.toNat; omega
  have done := finish s t b image same loc
  obtain ⟨sp,pc,fp,lr,r19,r20,kept,out⟩ := returned_one (ready s) t lo size link
    (ptr.trans (saved (ready s) lo (by omega)).2.1) mem
  refine ⟨restore (popOne t), ⟨(path 4).trans done.runs, by omega, ?_⟩, ⟨?_,pc,sp,?_,?_,out,same⟩⟩
  · obtain ⟨v,h,last⟩ := done.last
    exact ⟨v,by rw [show 4+n-1 = 3+n by omega, path]; exact h,last⟩
  · rw [kept 0 (by decide) (by decide) (by decide) (by decide)]
    exact value
  · intro i p q
    by_cases r : i = 19
    · subst i; exact r19
    by_cases u : i = 20
    · subst i; exact r20
    by_cases h : i = 29
    · subst i; exact fp
    by_cases k : i = 30
    · subst i; exact lr
    exact (kept i r u h k).trans (keep i p q r u h)
  · change t.flags = _
    rw [flags]
    change addFlags (s.regs 0) (~~~(s.regs 1 <<< 0)) 1 = _
    rw [BitVec.shiftLeft_zero, Mixed.minus_correct]

private theorem same (s : State) (x y : Bool) : (arm s x y).code = s.code := by
  cases x <;> cases y <;> rfl

private theorem mem (s : State) (x y : Bool) : (arm s x y).mem = (spillOne (ready s)).mem := by
  cases x <;> cases y <;> rfl

private theorem ptr (s : State) (x y : Bool) : (arm s x y).regs 29 = (save (ready s)).regs 29 := by
  exact arm_keep s x y 29 (by decide) (by decide) (by decide) (by decide)

theorem choice_correct (b : Bool) (s : State) (image : ChoiceLoaded b s)
    (lo : s.sp.toNat < Mixed.limit) (link : (s.regs 30).toNat < Mixed.limit)
    (room : (s.regs 28).toNat + 192 ≤ s.sp.toNat) :
    ∃ t, Mixed.Finishes 18 s t ∧ ChoiceReturns b s t := by
  let lt := decide ((s.regs 0).toNat < (s.regs 1).toNat)
  let t := arm s b lt
  have path (n : Nat) : run (n+14) s = run n t := by
    exact (prologue s b image room (n+3)).trans (arms s b image n)
  exact complete b s t image lo link room 14 path (arrive s b lt) (same s b lt) (mem s b lt)
    (ptr s b lt) (arm_preserves s b lt) (armFlags (cmp s) s.pc b lt) (arm_value s b)

end Compiled
