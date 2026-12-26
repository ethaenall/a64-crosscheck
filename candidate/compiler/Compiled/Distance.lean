-- SPDX-License-Identifier: Apache-2.0
import Compiled.Words
import Compiled.Stack
import Mixed.Correct

namespace Compiled
open A64
open Mixed (run)

/-- Only the compiler's 26 words are prescribed. Code elsewhere is arbitrary. -/
def Loaded (s : State) : Prop :=
  ∀ k : Fin 26, s.code (s.pc + BitVec.ofNat 64 (4 * k.val)).toNat = fnWords[k.val]?

private theorem instruction {s t : State} (image : Loaded s) (k : Fin 26) (i : Instr)
    (decoded : fnWords[k.val]? = some (encode i))
    (ok : decode (encode i) = some i)
    (same : t.code = s.code) (atPC : t.pc = s.pc + BitVec.ofNat 64 (4 * k.val)) (n : Nat) :
    run (n+1) t = run n (exec t i) :=
  Mixed.fetch (by rw [same, atPC, image k, decoded]) ok n

private def checked (s : State) : State :=
  exec (exec s (.subImm 9 31 192)) (.subsReg 31 9 28 0)

private def linear : Instr → Bool
  | .subImm .. | .subsReg .. | .stp .. | .addImm .. | .orrReg ..
  | .ldp .. | .subReg .. => true
  | _ => false

private theorem advance (s : State) (i : Instr) (h : linear i = true) :
    (exec s i).pc = s.pc + 4 := by
  have reg (u : State) (r : Fin 32) (v : Word) : (writeReg u r v).pc = u.pc := by
    unfold writeReg; split <;> rfl
  have sp (u : State) (r : Fin 32) (v : Word) : (writeRegSP u r v).pc = u.pc := by
    unfold writeRegSP; split
    · rfl
    · exact reg u r v
  cases i <;> first | contradiction | simp only [exec, reg, sp, nextPc]
  all_goals first | rfl | (split <;> first | rfl | (simp only [reg, sp] <;> rfl))

private theorem jump (s : State) : (exec s (.b 4)).pc = s.pc + 16 := rfl

-- At every step the kernel checks the fetch address and decoder round trip.
local macro "ins " h:ident k:num i:term : tactic =>
  `(tactic| (
    refine (instruction $h $k $i (by decide) (by decide) ?_ ?_ _).trans ?_
    · first | assumption | rfl
    · (try simp (disch := decide) only [advance, jump, BitVec.add_assoc, *]) <;> rfl
  ))

private theorem guard (s : State) (image : Loaded s) (n : Nat) :
    run (n+3) s = run n (exec (checked s) (.bCond 10 2)) := by
  refine (instruction image 0 (.subImm 9 31 192) (by decide) (by decide)
    rfl (BitVec.add_zero _).symm _).trans ?_
  ins image 1 (.subsReg 31 9 28 0)
  ins image 2 (.bCond 10 2)
  rfl

private theorem guard_flag (s : State) :
    condHolds (checked s).flags 10 = decide ((s.regs 28).toInt ≤ (s.sp - 192).toInt) := by
  change condHolds (addFlags (s.sp - 192) (~~~(s.regs 28 <<< 0)) 1) 10 = _
  rw [BitVec.shiftLeft_zero, Mixed.minus_correct]
  have opposite (f : Flags) : condHolds f 10 = !(condHolds f 11) := by
    change (f.n == f.v) = !!(f.n == f.v)
    rw [Bool.not_not]
  rw [opposite, Mixed.cmp_lt, ← decide_not]
  simp only [decide_eq_decide]
  omega

/-- The signed check also rejects a subtraction below address zero. -/
theorem guard_equiv (sp limit : Word) (lowSP : sp.toNat < 2^63)
    (lowLimit : limit.toNat < 2^63) :
    limit.toInt ≤ (sp - 192).toInt ↔ limit.toNat + 192 ≤ sp.toNat := by
  rw [BitVec.toInt_eq_toNat_of_lt (x := limit) (by omega), BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_sub, show (192 : Word).toNat = 192 from rfl]
  split <;> omega

private def ready (s : State) : State := { checked s with pc := s.pc + 16 }

private def compared (s : State) : State :=
  exec (exec (exec (enter (ready s)) (.orrReg 19 31 0 0))
    (.orrReg 20 31 1 0)) (.subsReg 31 0 1 0)

private theorem prologue (s : State) (image : Loaded s)
    (room : (s.regs 28).toInt ≤ (s.sp - 192).toInt) (n : Nat) :
    run (n+12) s = run n (exec (compared s) (.bCond 2 5)) := by
  rw [guard s image (n+9)]
  have pass : exec (checked s) (.bCond 10 2) = ready s := by
    rw [exec, guard_flag, if_pos (decide_eq_true room)]
    change { checked s with pc := s.pc + 4 + 4 + 8 } = _
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [pass]
  have loc : (ready s).pc = s.pc + 16 := rfl
  ins image 4 (.stp 29 30 31 3 126)
  ins image 5 (.addImm 29 31 0)
  ins image 6 (.subImm 31 31 176)
  ins image 7 (.stp 19 20 29 2 125)
  ins image 8 (.stp 21 22 29 2 123)
  ins image 9 (.orrReg 19 31 0 0)
  ins image 10 (.orrReg 20 31 1 0)
  ins image 11 (.subsReg 31 0 1 0)
  ins image 12 (.bCond 2 5)
  rfl

/-- A failed check branches to the runtime stub before any frame stores.
The execution of the stub is outside the function. -/
theorem guard_failure (s : State) (image : Loaded s)
    (lowSP : s.sp.toNat < 2^63) (lowLimit : (s.regs 28).toNat < 2^63)
    (short : s.sp.toNat < (s.regs 28).toNat + 192) :
    ∃ t, run 4 s = some t ∧ t.pc = s.pc - 1312 ∧ t.sp = s.sp ∧
         t.mem = s.mem ∧ t.regs 30 = s.regs 30 := by
  let t := nextPc (checked s)
  have loc : t.pc = s.pc + 12 := by
    change s.pc + 4 + 4 + 4 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have miss : exec (checked s) (.bCond 10 2) = t := by
    have fail := mt (guard_equiv s.sp (s.regs 28) lowSP lowLimit).mp (Nat.not_le.mpr short)
    rw [exec, guard_flag, if_neg (by simpa only [decide_eq_true_eq] using fail)]
  refine ⟨exec t (.b 0x3fffeb5), ?_, ?_, rfl, rfl, rfl⟩
  · rw [guard s image 1, miss]
    ins image 3 (.b 0x3fffeb5)
    rfl
  · rw [exec, loc, branchTarget, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl

private theorem cmp_flag (s : State) :
    condHolds (compared s).flags 2 = decide ((s.regs 1).toNat ≤ (s.regs 0).toNat) := by
  change condHolds (addFlags (s.regs 0) (~~~(s.regs 1 <<< 0)) 1) 2 = _
  rw [BitVec.shiftLeft_zero, Mixed.minus_correct, Mixed.cmp_cs]

private theorem cmp_pc (s : State) : (compared s).pc = s.pc + 48 := by
  have loc : (ready s).pc = s.pc + 16 := rfl
  simp (disch := decide) only [compared, enter, save, advance, loc, BitVec.add_assoc]
  rfl

private def arm (s : State) (offset : Word) := { compared s with pc := s.pc + offset }

private def subtract (t : State) (a b : Fin 32) : State :=
  exec (exec (exec t (.orrReg 1 31 b 0)) (.subReg 0 a b 0)) (.orrReg 21 31 0 0)

private def result (t : State) : State := exec t (.orrReg 0 31 21 0)

private def less (s : State) : State :=
  result (exec (subtract (arm s 52) 20 19) (.b 4))

private def greaterEqual (s : State) : State :=
  result (subtract (arm s 68) 19 20)

private theorem less_path (s : State) (image : Loaded s)
    (lt : (s.regs 0).toNat < (s.regs 1).toNat) (n : Nat) :
    run (n+5) (exec (compared s) (.bCond 2 5)) = run n (less s) := by
  have fall : exec (compared s) (.bCond 2 5) = arm s 52 := by
    rw [exec, cmp_flag, if_neg (by simp [lt]), nextPc, cmp_pc, BitVec.add_assoc]; rfl
  rw [fall]
  have loc : (arm s 52).pc = s.pc + 52 := rfl
  ins image 13 (.orrReg 1 31 19 0)
  ins image 14 (.subReg 0 20 19 0)
  ins image 15 (.orrReg 21 31 0 0)
  ins image 16 (.b 4)
  ins image 20 (.orrReg 0 31 21 0)
  rfl

private theorem ge_path (s : State) (image : Loaded s)
    (ge : (s.regs 1).toNat ≤ (s.regs 0).toNat) (n : Nat) :
    run (n+4) (exec (compared s) (.bCond 2 5)) = run n (greaterEqual s) := by
  have taken : exec (compared s) (.bCond 2 5) = arm s 68 := by
    rw [exec, cmp_flag, if_pos (decide_eq_true ge), cmp_pc, branchTarget19, BitVec.add_assoc]; rfl
  rw [taken]
  have loc : (arm s 68).pc = s.pc + 68 := rfl
  ins image 17 (.orrReg 1 31 20 0)
  ins image 18 (.subReg 0 19 20 0)
  ins image 19 (.orrReg 21 31 0 0)
  ins image 20 (.orrReg 0 31 21 0)
  rfl

private theorem epilogue (s t : State) (image : Loaded s)
    (same : t.code = s.code) (loc : t.pc = s.pc + 84) :
    Mixed.Finishes 5 t (leave t) := by
  let u := exec (exec (exec (exec t (.ldp 19 20 29 2 125))
    (.ldp 21 22 29 2 123)) (.addImm 31 29 0)) (.ldp 29 30 31 1 2)
  have first : run 4 t = some u := by
    ins image 21 (.ldp 19 20 29 2 125)
    ins image 22 (.ldp 21 22 29 2 123)
    ins image 23 (.addImm 31 29 0)
    ins image 24 (.ldp 29 30 31 1 2)
    rfl
  have last : u.code u.pc.toNat = some (encode (.ret 30)) := by
    have pc : u.pc = s.pc + 100 := by
      simp (disch := decide) only [u, advance, loc, BitVec.add_assoc]; rfl
    rw [pc, show u.code = s.code from same]
    exact image 25
  refine ⟨?_, by decide, u, first, last⟩
  rw [Mixed.appendRun 4 1, first]
  change run 1 u = _
  rw [Mixed.fetch last (by decide)]
  rfl

/-- The natural-number subtraction here is saturating, as in the AnTT
postcondition. The selected machine subtraction never wraps. -/
def distance (x y : Word) : Nat := (x.toNat - y.toNat) + (y.toNat - x.toNat)

private theorem arithmetic (x y : Word) (ge : y.toNat ≤ x.toNat) :
    (x - y).toNat = distance x y := by
  rw [BitVec.toNat_sub, distance]
  omega

private theorem less_value (s : State) (lt : (s.regs 0).toNat < (s.regs 1).toNat) :
    ((less s).regs 0).toNat = distance (s.regs 0) (s.regs 1) := by
  let mov := fun x : Word => 0 ||| (x <<< 0)
  have idm (x : Word) : mov x = x := by simp [mov]
  change (mov (mov (mov (s.regs 1) - (mov (s.regs 0) <<< 0)))).toNat = _
  simp only [idm, BitVec.shiftLeft_zero]
  rw [arithmetic _ _ (Nat.le_of_lt lt), distance, distance, Nat.add_comm]

private theorem ge_value (s : State) (ge : (s.regs 1).toNat ≤ (s.regs 0).toNat) :
    ((greaterEqual s).regs 0).toNat = distance (s.regs 0) (s.regs 1) := by
  let mov := fun x : Word => 0 ||| (x <<< 0)
  have idm (x : Word) : mov x = x := by simp [mov]
  change (mov (mov (mov (s.regs 0) - (mov (s.regs 1) <<< 0)))).toNat = _
  simp only [idm, BitVec.shiftLeft_zero]
  exact arithmetic _ _ ge

-- Keep the frame pointer abstract while proving that the arithmetic and
-- register moves preserve it. This avoids reducing the entire stack image.
private theorem keepFP (t : State) (a b : Fin 32) :
    (result (exec (subtract t a b) (.b 4))).regs 29 = t.regs 29 ∧
    (result (subtract t a b)).regs 29 = t.regs 29 := ⟨rfl, rfl⟩

private theorem compareFP (s : State) (i : Fin 32) (p : i ≠ 20) (q : i ≠ 19) :
    (compared s).regs i = (enter (ready s)).regs i := by
  change (if i = 20 then _ else if i = 19 then _ else (enter (ready s)).regs i) = _
  rw [if_neg p, if_neg q]

private def Preserved (s t : State) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 →
       i ≠ 29 → i ≠ 30 → t.regs i = s.regs i

private theorem kept (s : State) : Preserved s (less s) ∧ Preserved s (greaterEqual s) := by
  constructor <;> intro i h0 h1 h9 h19 h20 h21 h22 h29 h30
  all_goals
    change (if i = 0 then _ else if i = 21 then _ else if i = 0 then _ else
      if i = 1 then _ else if i = 20 then _ else if i = 19 then _ else
      if i = 29 then _ else if i = 9 then _ else s.regs i) = s.regs i
    rw [if_neg h0, if_neg h21, if_neg h0, if_neg h1, if_neg h20, if_neg h19, if_neg h29, if_neg h9]

structure Returns (s t : State) : Prop where
  value : (t.regs 0).toNat = distance (s.regs 0) (s.regs 1)
  pc : t.pc = s.regs 30
  sp : t.sp = s.sp
  other : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → t.regs i = s.regs i
  mem : ∀ a : Nat, a < s.sp.toNat - 56 ∨ s.sp.toNat ≤ a → t.mem a = s.mem a
  code : t.code = s.code
  flags : t.flags = Mixed.minusFlags (s.regs 0) (s.regs 1)

private theorem conclude (s t : State) (image : Loaded s)
    (lo : s.sp.toNat < Mixed.limit) (link : (s.regs 30).toNat < Mixed.limit)
    (space : 192 ≤ s.sp.toNat) (n : Nat) (arrive : ∀ m, run (m+n) s = run m t)
    (pc : t.pc = s.pc + 84) (same : t.code = s.code)
    (mem : t.mem = (enter (ready s)).mem)
    (fp : t.regs 29 = s.sp - 16) (keep : Preserved s t)
    (flags : t.flags = (compared s).flags)
    (value : (t.regs 0).toNat = distance (s.regs 0) (s.regs 1)) :
    ∃ u, Mixed.Finishes (5+n) s u ∧ Returns s u := by
  have size : 56 ≤ (ready s).sp.toNat := by change 56 ≤ s.sp.toNat; omega
  have done := epilogue s t image same pc
  obtain ⟨sp, back, x29, x30, x19, x20, x21, x22⟩ :=
    returned (ready s) t lo size link fp mem
  refine ⟨leave t, ⟨(arrive 5).trans done.runs, by omega, ?_⟩,
    ⟨?_, back, sp, ?_, ?_, same, ?_⟩⟩
  · obtain ⟨v, hv, last⟩ := done.last
    exact ⟨v, by rw [show 5+n-1 = 4+n by omega, arrive]; exact hv, last⟩
  · rw [untouched t 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact value
  · intro i h0 h1 h9
    by_cases p : i = 19
    · subst i; exact x19
    by_cases q : i = 20
    · subst i; exact x20
    by_cases r : i = 21
    · subst i; exact x21
    by_cases u : i = 22
    · subst i; exact x22
    by_cases h : i = 29
    · subst i; exact x29
    by_cases k : i = 30
    · subst i; exact x30
    exact (untouched t i p q r u h k).trans (keep i h0 h1 h9 p q r u h k)
  · intro a ha
    exact (congrFun mem a).trans (outside (ready s) lo size a ha)
  · change t.flags = _
    rw [flags]
    change addFlags (s.regs 0) (~~~(s.regs 1 <<< 0)) 1 = _
    rw [BitVec.shiftLeft_zero, Mixed.minus_correct]

def steps (x y : Word) : Nat := if x.toNat < y.toNat then 22 else 21

/-- Every input pair, every code base, arbitrary initial memory and register
values subject to the listed stack and return address conditions. -/
theorem distance_correct (s : State) (image : Loaded s)
    (lo : s.sp.toNat < Mixed.limit) (link : (s.regs 30).toNat < Mixed.limit)
    (lowSP : s.sp.toNat < 2^63) (room : (s.regs 28).toNat + 192 ≤ s.sp.toNat) :
    ∃ t, Mixed.Finishes (steps (s.regs 0) (s.regs 1)) s t ∧ Returns s t := by
  have pass : (s.regs 28).toInt ≤ (s.sp - 192).toInt :=
    (guard_equiv s.sp (s.regs 28) lowSP (by omega)).mpr room
  have fp : (compared s).regs 29 = s.sp - 16 :=
    (compareFP s 29 (by decide) (by decide)).trans (saved (ready s) lo (by change 16 ≤ s.sp.toNat; omega)).2.1
  by_cases lt : (s.regs 0).toNat < (s.regs 1).toNat
  · rw [steps, if_pos lt]
    refine conclude s (less s) image lo link (by omega) 17 ?_ ?_ rfl rfl
      ((keepFP (arm s 52) 20 19).1.trans fp)
      (kept s).1 rfl (less_value s lt)
    · intro m; rw [prologue s image pass (m+5), less_path s image lt]
    · have loc : (arm s 52).pc = s.pc + 52 := rfl
      simp (disch := decide) only [less, result, subtract, advance, jump, loc, BitVec.add_assoc]; rfl
  · rw [steps, if_neg lt]
    have ge := Nat.le_of_not_gt lt
    refine conclude s (greaterEqual s) image lo link (by omega) 16 ?_ ?_ rfl rfl
      ((keepFP (arm s 68) 19 20).2.trans fp)
      (kept s).2 rfl (ge_value s ge)
    · intro m; rw [prologue s image pass (m+4), ge_path s image ge]
    · have loc : (arm s 68).pc = s.pc + 68 := rfl
      simp (disch := decide) only [greaterEqual, result, subtract, advance, loc, BitVec.add_assoc]; rfl

end Compiled
