-- SPDX-License-Identifier: Apache-2.0
import Mixed.Basic

/-! Stack frames for Open Rattle's word-addressed memory, adapted from
A64Test.Calls in rattle-foundation/rattle #293. Register-based transfers
drop the top byte of a tagged address. In the low address range used here
the stack and return addresses retain every bit. -/

namespace Mixed
open A64

def limit : Nat := 2^55

private theorem untagged (a : Word) (lo : a.toNat < 2^55) : registerTarget a = a := by
  unfold registerTarget
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x00FFFFFFFFFFFFFF : Word).toNat = 2^56 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private def readSaved (s : State) (a : Word) : Word :=
  match s.mem a.toNat with
  | some w => w
  | none => 0

def enter (s : State) : State :=
  let a := s.sp - 16
  { s with sp := a, pc := s.pc + 24
           regs := fun i => if i = 30 then s.pc + 12 else if i = 29 then a else s.regs i
           mem := fun i => if i == a.toNat then some (s.regs 29)
                           else if i == (a+8).toNat then some (s.regs 30) else s.mem i }

-- This model has no alignment premise for a full-width pair.
abbrev StackOK (_ : Word) : Prop := True

theorem stackOK_enter (s : State) (_h : StackOK s.sp) (_space : 16 ≤ s.sp.toNat) :
    StackOK (enter s).sp := True.intro

def leave (t : State) : State :=
  { t with sp := t.sp + 16, pc := readSaved t (t.sp + 8)
           regs := fun i => if i = 30 then readSaved t (t.sp + 8)
                            else if i = 29 then readSaved t t.sp
                            else if i = 0 then t.regs 0 + t.regs 1 else t.regs i }

/-- A callee may change its own frames. The two words at and above its
entry SP still contain the caller's saved FP and LR. -/
theorem frame (s t : State) (v : Word) (f : Flags) (n : Nat)
    (space : n + 16 ≤ s.sp.toNat) (sub : Returns (enter s) t v f n) :
    Returns s (leave t) (v + s.regs 1) f (n+16) := by
  let a := s.sp - 16
  have ha : a.toNat + 16 = s.sp.toNat := by
    simp only [a, BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
  have hb : (a+8).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  have hsp : (enter s).sp = a := rfl
  have p : readSaved t t.sp = s.regs 29 := by
    rw [sub.sp, hsp, readSaved, sub.mem _ (.inr (by rw [hsp]; omega))]
    simp [enter, a]
  have q : readSaved t (t.sp+8) = s.regs 30 := by
    rw [sub.sp, hsp, readSaved, sub.mem _ (.inr (by rw [hsp]; omega))]
    have diff : (a + 8).toNat ≠ a.toNat := by omega
    simp only [enter, ← show a = s.sp - 16 from rfl, beq_iff_eq, if_neg diff, if_true]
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
    have h1 : i ≠ a.toNat := by omega
    have h2 : i ≠ (a+8).toNat := by omega
    simp only [enter, ← show a = s.sp - 16 from rfl, beq_iff_eq, if_neg h1, if_neg h2]

theorem push (s : State) (lo : s.sp.toNat < limit) (space : 16 ≤ s.sp.toNat)
    (_aligned : StackOK s.sp) :
    exec (exec (exec s (.stp 29 30 31 3 126)) (.addImm 29 31 0)) (.bl 4) = enter s := by
  unfold limit at lo
  have sub16 : s.sp + pairOffset 126 = s.sp - 16 := by
    rw [show pairOffset 126 = -16 from by decide, BitVec.sub_eq_add_neg]
  have addr : registerTarget (s.sp - 16) = s.sp - 16 := by
    apply untagged
    simp only [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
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
    Bool.false_eq_true, if_false, if_true, sub16, addr,
    show BitVec.ofNat 64 4 = 4 from rfl, show BitVec.ofNat 64 0 = 0 from rfl,
    show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x, jump, enter]
  simp only [BitVec.add_assoc]
  rfl

theorem ret (s : State) (link : (s.regs 30).toNat < limit) :
    exec s (.ret 30) = {s with pc := s.regs 30} := by
  change {s with pc := registerTarget (s.regs 30)} = _
  rw [untagged _ link]

theorem pop (s : State) (lo : s.sp.toNat < limit) (link : (leave s).pc.toNat < limit)
    (_aligned : StackOK s.sp) :
    exec (exec (exec s (.addReg 0 0 1 0)) (.ldp 29 30 31 1 2)) (.ret 30) = leave s := by
  simp only [exec, BitVec.shiftLeft_zero]
  change { leave s with
    pc := registerTarget (readSaved s (registerTarget s.sp + 8))
    regs := fun i => if i = 30 then readSaved s (registerTarget s.sp + 8)
                     else if i = 29 then readSaved s (registerTarget s.sp)
                     else if i = 0 then s.regs 0 + s.regs 1 else s.regs i } = _
  rw [untagged _ lo, untagged (readSaved s (s.sp + 8)) link]
  rfl

end Mixed
