-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Ethan's Foundation #293 for flag-changing programs and dynamic step counts.
import Mixed.Basic
import A64Test.Memory

namespace Mixed
open A64 A64Test

/-- Foundation uses all 64 bits of a register address. The same proof
interface also supports the smaller untagged domain in Open Rattle. -/
def limit : Nat := 2^64

private theorem saved (s : State) (a : Word) (x y : Word) :
    let t := writeMem (writeMem s a x) (a + 8) y
    readMem t a = x ∧ readMem t (a + 8) = y := by
  dsimp
  have eight : (8#64).toNat = 8 := rfl
  rw [readMem_writeMem_apart, readMem_writeMem, readMem_writeMem]
  · exact ⟨rfl, rfl⟩
  · simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega

private theorem unchanged (s : State) (b v : Word) (a : Nat)
    (bound : b.toNat + 8 ≤ 2 ^ 64) (out : a < b.toNat ∨ b.toNat + 8 ≤ a) :
    (writeMem s b v).mem a = s.mem a := by
  simp only [writeMem, BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> first | rfl | omega

private theorem restoreRead {s t : State} {v : Word} {f : Flags} {n : Nat}
    (h : Returns s t v f n) (a : Word) (lo : s.sp.toNat ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 2 ^ 64) : readMem t a = readMem s a := by
  have eq (k : Word) (hk : k.toNat < 8) : readByte t (a+k) = readByte s (a+k) := by
    rw [readByte, readByte, h.mem _ (.inr (by simp only [BitVec.toNat_add]; omega))]
  have eq0 : readByte t a = readByte s a := by rw [readByte, readByte, h.mem _ (.inr lo)]
  rw [readMem, readMem, eq 7 (by decide), eq 6 (by decide), eq 5 (by decide),
      eq 4 (by decide), eq 3 (by decide), eq 2 (by decide), eq 1 (by decide), eq0]

def enter (s : State) : State :=
  let a := s.sp - 16
  { s with sp := a, pc := s.pc + 24
           regs := fun i => if i = 30 then s.pc + 12 else if i = 29 then a else s.regs i
           mem := (writeMem (writeMem s a (s.regs 29)) (a+8) (s.regs 30)).mem }

-- This model has no alignment premise for a full-width pair.
abbrev StackOK (_ : Word) : Prop := True

theorem stackOK_enter (s : State) (_h : StackOK s.sp) (_space : 16 ≤ s.sp.toNat) :
    StackOK (enter s).sp := True.intro

def leave (t : State) : State :=
  { t with sp := t.sp + 16, pc := readMem t (t.sp + 8)
           regs := fun i => if i = 30 then readMem t (t.sp + 8)
                            else if i = 29 then readMem t t.sp
                            else if i = 0 then t.regs 0 + t.regs 1 else t.regs i }

theorem frame (s t : State) (v : Word) (f : Flags) (n : Nat)
    (space : n + 16 ≤ s.sp.toNat) (sub : Returns (enter s) t v f n) :
    Returns s (leave t) (v + s.regs 1) f (n+16) := by
  let a := s.sp - 16
  have ha : a.toNat + 16 = s.sp.toNat := by
    simp only [a, BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
  have hb : (a+8).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  have hsp : (enter s).sp = a := rfl
  have st := saved s a (s.regs 29) (s.regs 30)
  have p : readMem t t.sp = s.regs 29 := by
    rw [sub.sp, hsp, restoreRead sub a (by rw [hsp]; omega) (by omega)]
    exact st.1
  have q : readMem t (t.sp+8) = s.regs 30 := by
    rw [sub.sp, hsp, restoreRead sub (a+8) (by rw [hsp]; omega) (by omega)]
    exact st.2
  have value : (leave t).regs 0 = v + s.regs 1 := by
    change t.regs 0 + t.regs 1 = _
    rw [sub.value, sub.other 1 (by decide)]; rfl
  refine ⟨value, ?_, q, ?_, sub.flags, sub.code, ?_⟩
  · intro i hi
    simp only [leave, p, q, sub.other i hi, enter, if_neg hi]
    split <;> subst_vars <;> first | rfl | split <;> subst_vars <;> rfl
  · change t.sp + 16 = s.sp
    rw [sub.sp, hsp, BitVec.sub_add_cancel]
  · intro i hi
    rw [show (leave t).mem = t.mem from rfl, sub.mem i (by rw [hsp]; omega)]
    change (writeMem (writeMem s a _) (a+8) _).mem i = _
    rw [unchanged _ (a+8) _ i (by omega) (by omega),
        unchanged _ a _ i (by omega) (by omega)]

theorem push (s : State) (_lo : s.sp.toNat < limit) (_space : 16 ≤ s.sp.toNat)
    (_aligned : StackOK s.sp) :
    exec (exec (exec s (.stp 29 30 31 3 126)) (.addImm 29 31 0)) (.bl 4) = enter s := by
  have sub16 : s.sp + pairOffset 126 = s.sp - 16 := by
    rw [show pairOffset 126 = -16 from by decide, BitVec.sub_eq_add_neg]
  have jump : branchTarget (s.pc + 4 + 4) 4 = s.pc + 24 := by
    change s.pc + 4 + 4 + 16 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp only [exec, nextPc, readReg, readRegSP, writeRegSP, writeReg,
    show ((31 : Fin 32).val == 31) = true from rfl,
    show ((29 : Fin 32).val == 31) = false from rfl,
    show ((30 : Fin 32).val == 31) = false from rfl,
    show ((3 : Fin 4).val == 1) = false from rfl,
    show ((3 : Fin 4).val == 2) = false from rfl,
    Bool.false_eq_true, if_false, if_true, sub16,
    show BitVec.ofNat 64 4 = 4 from rfl, show BitVec.ofNat 64 0 = 0 from rfl,
    writeMem, show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x, jump, enter]
  simp only [BitVec.add_assoc]
  rfl

theorem pop (s : State) (_lo : s.sp.toNat < limit) (_link : (leave s).pc.toNat < limit)
    (_aligned : StackOK s.sp) :
    exec (exec (exec s (.addReg 0 0 1 0)) (.ldp 29 30 31 1 2)) (.ret 30) = leave s := by
  simp only [exec, BitVec.shiftLeft_zero]
  rfl

theorem ret (s : State) (_link : (s.regs 30).toNat < limit) : exec s (.ret 30) = {s with pc := s.regs 30} := rfl

end Mixed
