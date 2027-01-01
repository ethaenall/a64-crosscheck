-- SPDX-License-Identifier: Apache-2.0
-- The BLR images follow Ethan's rattle-foundation/rattle #1553, and
-- Saad Fikri proposed the BL .+4 control in his review of that change.
-- The stack proof adapts Ethan's #293, arm64-model/test/A64Test/Calls.lean.
import A64

/-! The three functions use the same nine-word layout. Offsets are in bytes
from the address of the first instruction. The callee at +28 adds its link
to X0. The control links directly to +16, where the caller adds X1.
The model has separate code and data maps and a 16-byte SP alignment check. -/

namespace Indirect
open A64

private def image (adr call : BitVec 32) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, adr, call, 0x8b010000, 0xa8c17bfd,
   0xd65f03c0, 0x8b1e0000, 0xd65f03c0]

def blr16 := image 0x100000b0 0xd63f0200
def blr30 := image 0x100000be 0xd63f03c0
def skip := image 0x100000be 0x94000001

/-- State after the prologue, before the ADR at +8. -/
private def pushed (s : State) : State :=
  let a := s.sp - 16
  { s with pc := s.pc + 8, sp := a
           regs := fun i => if i = 29 then a else s.regs i
           mem := (writeMem (writeMem s a (s.regs 29)) (a + 8) (s.regs 30)).mem }

private theorem prologue (s : State) (aligned : s.sp.toNat % 16 = 0)
    (ha : s.code s.pc.toNat = some 0xa9bf7bfd)
    (hb : s.code (s.pc + 4).toNat = some 0x910003fd) :
    run 2 s = some (pushed s) := by
  rw [run_of_decode (i := .stp 29 30 31 3 126) 1 ha (by decide)
    (by simp [spFault, baseOf, aligned])]
  rw [run_of_decode (i := .addImm 29 31 0) 0 (w := 0x910003fd) (by exact hb) (by decide) rfl]
  have sub16 : s.sp + pairOffset 126 = s.sp - 16 := by
    rw [show pairOffset 126 = -16 by decide, BitVec.sub_eq_add_neg]
  simp +decide [run, exec, nextPc, readReg, readRegSP, writeRegSP, writeReg, writeMem,
    sub16, BitVec.add_assoc, pushed]

/-- Starting at ADR, the return site is eight bytes ahead. -/
private def resumed (u : State) (x ip : Word) : State :=
  { u with pc := u.pc + 8
           regs := fun i => if i = 0 then x else if i = 30 then u.pc + 8
                            else if i = 16 then ip else u.regs i }

-- The only difference between the two BLRs is the register selected by
-- ADR and BLR. In particular the X30 case must use its pre-call value.
private theorem indirect (u : State) (r : Fin 32) (hr : r = 16 ∨ r = 30)
    (ha : u.code u.pc.toNat = some (encode (.adr r 20)))
    (hb : u.code (u.pc + 4).toNat = some (encode (.blr r)))
    (hc : u.code (u.pc + 20).toNat = some 0x8b1e0000)
    (hd : u.code (u.pc + 20 + 4).toNat = some 0xd65f03c0) :
    run 4 u = some (resumed u (u.regs 0 + (u.pc + 8))
      (if r = 16 then u.pc + 20 else u.regs 16)) := by
  have da : decode (encode (.adr r 20)) = some (.adr r 20) := by
    rcases hr with rfl | rfl <;> decide
  have db : decode (encode (.blr r)) = some (.blr r) := by
    rcases hr with rfl | rfl <;> decide
  rw [run_of_decode 3 ha da rfl]
  rcases hr with rfl | rfl
  all_goals
    rw [run_of_decode 2 (by exact hb) db rfl]
    rw [run_of_decode (i := .addReg 0 0 30 0) 1 (w := 0x8b1e0000) (by exact hc) (by decide) rfl]
    rw [run_of_decode (i := .ret 30) 0 (w := 0xd65f03c0) (by exact hd) (by decide) rfl]
    simp +decide [run, exec, readReg, writeReg, nextPc, resumed, BitVec.add_assoc,
      show signedImm 21 20 = 20 by decide]
  funext i
  by_cases h : i = 16 <;> simp +contextual +decide [h]

private theorem direct (u : State)
    (ha : u.code u.pc.toNat = some 0x100000be)
    (hb : u.code (u.pc + 4).toNat = some 0x94000001) :
    run 2 u = some (resumed u (u.regs 0) (u.regs 16)) := by
  rw [run_of_decode (i := .adr 30 20) 1 ha (by decide) rfl]
  rw [run_of_decode (i := .bl 1) 0 (w := 0x94000001) (by exact hb) (by decide) rfl]
  simp +decide [run, exec, writeReg, nextPc, resumed, branchTarget, BitVec.add_assoc]
  funext i
  by_cases h : i = 0 <;> by_cases k : i = 16 <;> simp +contextual +decide [h, k]

private def popped (t : State) : State :=
  { t with pc := readMem t (t.sp + 8), sp := t.sp + 16
           regs := fun i => if i = 30 then readMem t (t.sp + 8)
                            else if i = 29 then readMem t t.sp
                            else if i = 0 then t.regs 0 + t.regs 1 else t.regs i }

private theorem epilogue (t : State) (aligned : t.sp.toNat % 16 = 0)
    (ha : t.code t.pc.toNat = some 0x8b010000)
    (hb : t.code (t.pc + 4).toNat = some 0xa8c17bfd)
    (hc : t.code (t.pc + 4 + 4).toNat = some 0xd65f03c0) :
    run 3 t = some (popped t) := by
  rw [run_of_decode (i := .addReg 0 0 1 0) 2 ha (by decide) rfl]
  rw [run_of_decode (i := .ldp 29 30 31 1 2) 1 (w := 0xa8c17bfd) (by exact hb) (by decide)
    (by have sp : (exec t (.addReg 0 0 1 0)).sp = t.sp := rfl
        simp [spFault, baseOf, sp, aligned])]
  rw [run_of_decode (i := .ret 30) 0 (w := 0xd65f03c0) (by exact hc) (by decide) rfl]
  simp only [run, exec, BitVec.shiftLeft_zero]
  rfl

/-- The only scratch register besides X0 is X16, whose final value is
specified for each image. All arithmetic on registers is modulo 2^64. -/
structure Outcome (s t : State) (value ip : Word) : Prop where
  x0 : t.regs 0 = value
  x16 : t.regs 16 = ip
  other : ∀ i, i ≠ 0 → i ≠ 16 → t.regs i = s.regs i
  pc : t.pc = s.regs 30
  sp : t.sp = s.sp
  flags : t.flags = s.flags
  vectors : t.vregs = s.vregs
  code : t.code = s.code
  saved : let a := s.sp - 16
          t.mem = (writeMem (writeMem s a (s.regs 29)) (a + 8) (s.regs 30)).mem
  mem : ∀ a : Nat, a < s.sp.toNat - 16 ∨ s.sp.toNat ≤ a → t.mem a = s.mem a

private theorem unchanged (s : State) (b v : Word) (a : Nat)
    (bound : b.toNat + 8 ≤ 2 ^ 64) (out : a < b.toNat ∨ b.toNat + 8 ≤ a) :
    (writeMem s b v).mem a = s.mem a := by
  simp only [writeMem, BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> first | rfl | omega

private theorem sameRead (s t : State) (a : Word) (h : s.mem = t.mem) :
    readMem s a = readMem t a := by
  simp only [readMem, readByte, h]

private theorem outcome (s : State) (x ip : Word) (space : 16 ≤ s.sp.toNat) :
    Outcome s (popped (resumed (pushed s) x ip)) (x + s.regs 1) ip := by
  let a := s.sp - 16
  let frame := writeMem (writeMem s a (s.regs 29)) (a + 8) (s.regs 30)
  have ha : a.toNat + 16 = s.sp.toNat := by
    simp only [a, BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]
    omega
  have hb : (a + 8).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    omega
  have fp : readMem frame a = s.regs 29 := by
    unfold frame
    rw [readMem_writeMem_apart, readMem_writeMem]
    all_goals simp only [BitVec.toNat_sub]; omega
  have lr : readMem frame (a + 8) = s.regs 30 := readMem_writeMem _ _ _
  let t := resumed (pushed s) x ip
  have m : t.mem = frame.mem := rfl
  have fp' : readMem t t.sp = s.regs 29 := (sameRead _ _ _ m).trans fp
  have lr' : readMem t (t.sp + 8) = s.regs 30 := (sameRead _ _ _ m).trans lr
  refine ⟨rfl, rfl, ?_, lr', ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro i h0 h16
    change (popped t).regs i = _
    simp only [popped, lr', fp', if_neg h0]
    by_cases h30 : i = 30
    · subst i; rfl
    by_cases h29 : i = 29
    · subst i; rfl
    rw [if_neg h30, if_neg h29]
    simp only [t, resumed, pushed, if_neg h0, if_neg h16, if_neg h29, if_neg h30]
  · exact BitVec.sub_add_cancel s.sp 16
  · intro i hi
    change frame.mem i = _
    unfold frame
    rw [unchanged _ (a+8) _ i (by omega) (by omega), unchanged _ a _ i (by omega) (by omega)]

-- Split at ADR and at the caller's addition. Both calls fetch the last
-- two words before the three words at the return site. The control skips
-- those two words but is loaded from the same size image.
private theorem execute (s : State) (adr call : BitVec 32) (n : Nat) (x ip : Word)
    (words : loaded s.code s.pc (image adr call))
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (body : let u := pushed s
            u.code u.pc.toNat = some adr →
            u.code (u.pc + 4).toNat = some call →
            u.code (u.pc + 20).toNat = some 0x8b1e0000 →
            u.code (u.pc + 20 + 4).toNat = some 0xd65f03c0 →
            run n u = some (resumed u x ip)) :
    ∃ t, run (2 + n + 3) s = some t ∧ Outcome s t (x + s.regs 1) ip := by
  simp only [image, loaded] at words
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := words
  simp only [BitVec.add_assoc] at h2 h3 h4 h5 h6 h7 h8
  have mid := body h2 (by simp only [pushed, BitVec.add_assoc]; exact h3)
    (by simp only [pushed, BitVec.add_assoc]; exact h7)
    (by simp only [pushed, BitVec.add_assoc]; exact h8)
  let t := resumed (pushed s) x ip
  have last : run 3 t = some (popped t) := by
    apply epilogue
    · change (s.sp - 16).toNat % 16 = 0
      simp only [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]
      omega
    · simp only [t, resumed, pushed, BitVec.add_assoc]; exact h4
    · simp only [t, resumed, pushed, BitVec.add_assoc]; exact h5
    · simp only [t, resumed, pushed, BitVec.add_assoc]; exact h6
  exact ⟨_, run_join (run_join (prologue s aligned h0 h1) mid) last, outcome s x ip space⟩

/-- BLR X16 uses X16 for the callee's address and X30 for its link. -/
theorem blr16_correct (s : State) (words : loaded s.code s.pc blr16)
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t, run 9 s = some t ∧
      Outcome s t (s.regs 0 + (s.pc + 16) + s.regs 1) (s.pc + 28) := by
  refine execute s _ _ 4 _ _ words space aligned ?_
  intro u ha hb hc hd
  have h := indirect u 16 (.inl rfl) ha hb hc hd
  simpa +decide [u, pushed, BitVec.add_assoc] using h

/-- BLR X30 must read its target before replacing X30 with its link. -/
theorem blr30_correct (s : State) (words : loaded s.code s.pc blr30)
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t, run 9 s = some t ∧
      Outcome s t (s.regs 0 + (s.pc + 16) + s.regs 1) (s.regs 16) := by
  refine execute s _ _ 4 _ _ words space aligned ?_
  intro u ha hb hc hd
  have h := indirect u 30 (.inr rfl) ha hb hc hd
  simpa +decide [u, pushed, BitVec.add_assoc] using h

/-- BL .+4 writes the same link but jumps directly to the caller's addition. -/
theorem skip_correct (s : State) (words : loaded s.code s.pc skip)
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t, run 7 s = some t ∧ Outcome s t (s.regs 0 + s.regs 1) (s.regs 16) := by
  refine execute s _ _ 2 _ _ words space aligned ?_
  intro u ha hb _ _
  exact direct u ha hb

/-- At any common load address where the image fits without wrapping, the
two executions finish with the same caller state except for X0 and code.
The control runs from a copy of the entry state with a different code map. -/
theorem distinguishes_skip (s : State) (control : Nat → Option (BitVec 32))
    (words : loaded s.code s.pc blr30) (replacement : loaded control s.pc skip)
    (fits : s.pc.toNat + 36 ≤ 2^64)
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t u, run 9 s = some t ∧ run 7 {s with code := control} = some u ∧
      t.regs 0 ≠ u.regs 0 ∧ (∀ i, i ≠ 0 → t.regs i = u.regs i) ∧
      t.pc = u.pc ∧ t.sp = u.sp ∧ t.flags = u.flags ∧ t.vregs = u.vregs ∧ t.mem = u.mem := by
  obtain ⟨t, ht, real⟩ := blr30_correct s words space aligned
  obtain ⟨u, hu, test⟩ := skip_correct {s with code := control} replacement space aligned
  refine ⟨t, u, ht, hu, ?_, ?_, real.pc.trans test.pc.symm, real.sp.trans test.sp.symm,
    real.flags.trans test.flags.symm, real.vectors.trans test.vectors.symm,
    real.saved.trans test.saved.symm⟩
  · rw [real.x0, test.x0]
    change s.regs 0 + (s.pc + 16) + s.regs 1 ≠ s.regs 0 + s.regs 1
    intro eq
    have lhs := congrArg (· - s.regs 1) eq
    rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel, BitVec.add_comm] at lhs
    have zero := congrArg (· - s.regs 0) lhs
    rw [BitVec.add_sub_cancel, BitVec.sub_self] at zero
    have bad := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl, BitVec.toNat_zero] at bad
    omega
  · intro i h
    by_cases h16 : i = 16
    · subst i
      exact real.x16.trans test.x16.symm
    exact (real.other i h h16).trans (test.other i h h16).symm

end Indirect
