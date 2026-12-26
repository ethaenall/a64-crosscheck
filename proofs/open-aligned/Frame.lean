-- SPDX-License-Identifier: Apache-2.0
import Mixed.Basic

/-! Stack frames for Open Rattle's aligned word memory, adapted from
A64Test.Calls in rattle-foundation/rattle #293. Register-based transfers
drop the top byte of a tagged address. In the low address range used here
the stack and return addresses retain every bit. -/

namespace Mixed
open A64

def limit : Nat := 2^55

/-- An unaligned frame can change the aligned memory cell below its
lowest byte. The stack pointer in the native and replay readers is aligned. -/
def StackOK (w : Word) : Prop := w.toNat % 16 = 0

-- SP = 17 reserves [1,17), yet STP changes cell zero in this memory model.
example :
    let s : State := { regs := fun _ => 1, sp := 17, pc := 0,
                       code := fun _ => none, mem := fun _ => none }
    (exec s (.stp 29 30 31 3 126)).mem 0 = some 256 := by decide

/-- Eight little-endian byte slices reassemble to the original 64-bit word. -/
private theorem assemble (w : Word) (byte : Nat → Nat)
    (h : ∀ i, i < 8 → byte i = (w >>> (8*i)).toNat % 256) :
    BitVec.ofNat 64 ((List.range 8).foldr (fun i n => 256 * n + byte i) 0) = w := by
  have same : (List.range 8).map byte =
      (List.range 8).map (fun i => (w >>> (8*i)).toNat % 256) :=
    List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  have digits := congrArg (List.foldr (fun b n : Nat => 256 * n + b) 0) same
  simp only [List.foldr_map] at digits
  rw [digits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem wordLoad (s : State) (a : Word) (aligned : a.toNat % 8 = 0) :
    load s 3 a = (s.mem a.toNat).getD 0 := by
  unfold load
  apply assemble
  intro i hi
  have off : (a.toNat + i) % 8 = i := by omega
  rw [byteAt, off, Nat.add_sub_cancel]

/-- A store can affect neighboring cells only when the address is unaligned. -/
private theorem wordStore (s : State) (a w : Word) (aligned : a.toNat % 8 = 0) :
    store s 3 a w = {s with mem := fun j => if j == a.toNat then some w else s.mem j} := by
  simp only [store, show (1 <<< (3 : Fin 4).val : Nat) = 8 from rfl]
  congr 1
  funext j
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases eq : j = a.toNat
  · subst j
    rw [if_pos (by omega), if_pos rfl]
    apply congrArg some
    apply assemble
    intro i hi
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_neg eq]

private theorem writePair (s : State) (a x y : Word) (aligned : a.toNat % 8 = 0) :
    store (store s 3 a x) 3 (a + 8) y =
      {s with mem := fun i => if i == a.toNat then some x
                               else if i == (a + 8).toNat then some y else s.mem i} := by
  have off := BitVec.toNat_add a 8
  rw [show (8 : Word).toNat = 8 from rfl] at off
  rw [wordStore _ _ _ (by omega), wordStore _ _ _ aligned]
  congr 1
  funext i
  simp only [beq_iff_eq]
  split <;> split <;> first | rfl | omega

private theorem untagged (a : Word) (lo : a.toNat < 2^55) : registerTarget a = a := by
  unfold registerTarget
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x00FFFFFFFFFFFFFF : Word).toNat = 2^56 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private def readSaved (s : State) (a : Word) : Word :=
  (s.mem a.toNat).getD 0

def enter (s : State) : State :=
  let a := s.sp - 16
  { s with sp := a, pc := s.pc + 24
           regs := fun i => if i = 30 then s.pc + 12 else if i = 29 then a else s.regs i
           mem := fun i => if i == a.toNat then some (s.regs 29)
                           else if i == (a+8).toNat then some (s.regs 30) else s.mem i }

theorem stackOK_enter (s : State) (h : StackOK s.sp) (space : 16 ≤ s.sp.toNat) :
    StackOK (enter s).sp := by
  unfold StackOK at *
  change (s.sp - 16).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (show (16 : Word) ≤ s.sp from space),
      show (16 : Word).toNat = 16 from rfl]
  omega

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
    simp only [enter, ← show a = s.sp - 16 from rfl, beq_iff_eq, if_neg diff, if_true, Option.getD]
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
    (aligned : StackOK s.sp) :
    exec (exec (exec s (.stp 29 30 31 3 126)) (.addImm 29 31 0)) (.bl 4) = enter s := by
  unfold limit at lo
  have sub16 : s.sp + pairOffset 126 = s.sp - 16 := by
    rw [show pairOffset 126 = -16 from by decide, BitVec.sub_eq_add_neg]
  have addr : registerTarget (s.sp - 16) = s.sp - 16 := by
    apply untagged
    simp only [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
  have saved : (s.sp - 16).toNat % 8 = 0 := by
    have h : (s.sp - 16).toNat % 16 = 0 := stackOK_enter s aligned space
    omega
  have jump : branchTarget 26 (s.pc + 4 + 4) 4 = s.pc + 24 := by
    change s.pc + 4 + 4 + 16 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp only [exec, nextPc, dataAddress, readReg, readRegSP, writeRegSP, writeReg,
    show ((31 : Fin 32).val == 31) = true from rfl,
    show ((29 : Fin 32).val == 31) = false from rfl,
    show ((30 : Fin 32).val == 31) = false from rfl,
    show ((3 : Fin 4).val == 1) = false from rfl,
    show ((3 : Fin 4).val == 2) = false from rfl,
    Bool.false_eq_true, if_false, if_true, sub16, addr, writePair _ _ _ _ saved,
    show BitVec.ofNat 64 4 = 4 from rfl, show BitVec.ofNat 64 0 = 0 from rfl,
    show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x, jump, enter]
  simp only [BitVec.add_assoc]
  rfl

theorem ret (s : State) (link : (s.regs 30).toNat < limit) :
    exec s (.ret 30) = {s with pc := s.regs 30} := by
  change {s with pc := registerTarget (s.regs 30)} = _
  rw [untagged _ link]

theorem pop (s : State) (lo : s.sp.toNat < limit) (link : (leave s).pc.toNat < limit)
    (aligned : StackOK s.sp) :
    exec (exec (exec s (.addReg 0 0 1 0)) (.ldp 29 30 31 1 2)) (.ret 30) = leave s := by
  unfold StackOK at aligned
  have h1 : s.sp.toNat % 8 = 0 := by omega
  have h2 : (s.sp + 8).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  simp only [exec, BitVec.shiftLeft_zero, dataAddress, readRegSP, nextPc, writeReg,
    show ((31 : Fin 32).val == 31) = true from rfl,
    show ((0 : Fin 32).val == 31) = false from rfl,
    show ((1 : Fin 4).val == 1) = true from rfl,
    Bool.false_eq_true, if_false, if_true,
    show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x, untagged _ lo,
    wordLoad _ _ h1, wordLoad _ _ h2]
  change { leave s with pc := registerTarget (readSaved s (s.sp + 8)) } = _
  rw [untagged (readSaved s (s.sp + 8)) link]
  rfl

end Mixed
