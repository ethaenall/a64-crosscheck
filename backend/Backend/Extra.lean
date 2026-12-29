-- SPDX-License-Identifier: Apache-2.0
import Backend.MoveNot

/-! Local instruction rules for words missing from both pinned decoders.
Keep the original step (including MOVN) first. Use the model's own RET
semantics for register targets, so Open Rattle still handles address tags. -/
namespace Backend.Extra
open A64 Backend.Bridge

inductive Binary where
  | udiv | sdiv | lsl | lsr | asr | ror

inductive Op where
  | adr (rd : Fin 32) (delta : BitVec 21)
  | branch (link : Bool) (rn : Fin 32)
  | binary (op : Binary) (rd rn rm : Fin 32)
  | msub (rd rn rm ra : Fin 32)
  | field (signed : Bool) (rd rn : Fin 32) (r last : BitVec 6)

/-- Only the 64-bit forms. Both fixed zero fields of BR and BLR matter. -/
def parse (w : BitVec 32) : Option Op :=
  let d := (w.extractLsb' 0 5).toFin
  let n := (w.extractLsb' 5 5).toFin
  let m := (w.extractLsb' 16 5).toFin
  let subop := w.extractLsb' 10 6
  let tag := w.extractLsb' 22 10
  if w.extractLsb' 31 1 == 0 && w.extractLsb' 24 5 == 16 then
    some (.adr d (w.extractLsb' 5 19 ++ w.extractLsb' 29 2))
  else if tag == 0x34d || tag == 0x24d then
    some (.field (tag == 0x24d) d n (w.extractLsb' 16 6) subop)
  else if w.extractLsb' 21 11 == 0x4d6 then
    if subop == 2 then some (.binary .udiv d n m)
    else if subop == 3 then some (.binary .sdiv d n m)
    else if subop == 8 then some (.binary .lsl d n m)
    else if subop == 9 then some (.binary .lsr d n m)
    else if subop == 10 then some (.binary .asr d n m)
    else if subop == 11 then some (.binary .ror d n m)
    else none
  else if w.extractLsb' 21 11 == 0x4d8 && w.extractLsb' 15 1 == 1 then
    some (.msub d n m (w.extractLsb' 10 5).toFin)
  else if subop == 0 && w.extractLsb' 0 5 == 0 then
    if w.extractLsb' 16 16 == 0xd61f then some (.branch false n)
    else if w.extractLsb' 16 16 == 0xd63f then some (.branch true n)
    else none
  else none

def binary (op : Binary) (x y : Word) : Word :=
  let k := y.toNat % 64
  match op with
  | .udiv => x / y
  | .sdiv => x.sdiv y
  | .lsl => x <<< k
  | .lsr => x >>> k
  | .asr => x.sshiftRight k
  | .ror => x.rotateRight k

/-- A wrapping field inserts the low bits above a run of zeros.
A nonwrapping field extracts bits last through r, inclusive. -/
def bitfield (signed : Bool) (x : Word) (r last : Nat) : Word :=
  let extend := fun (width : Nat) (v : Word) =>
    if signed then (v.setWidth width).signExtend 64 else (v.setWidth width).setWidth 64
  if r ≤ last then extend (last + 1 - r) (x >>> r)
  else extend (last + 1) x <<< (64 - r)

def execute (s : State) : Op → State
  | .adr d imm => writeReg (nextPc s) d (s.pc + imm.signExtend 64)
  | .branch link n =>
    let jumped := exec s (.ret n)
    if link then writeReg jumped 30 (s.pc + 4) else jumped
  | .binary op d n m => writeReg (nextPc s) d (binary op (readReg s n) (readReg s m))
  | .msub d n m a => writeReg (nextPc s) d (readReg s a - readReg s n * readReg s m)
  | .field signed d n r last =>
    writeReg (nextPc s) d (bitfield signed (readReg s n) r.toNat last.toNat)

def step (s : State) : Option State :=
  match MoveNot.step s with
  | some t => some t
  | none => (s.code s.pc.toNat >>= parse).map (execute s)

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => step s >>= run n

theorem run_of_movn (n : Nat) (s t : State) (success : MoveNot.run n s = some t) :
    run n s = some t := by
  induction n generalizing s with
  | zero => exact success
  | succ n ih =>
    rw [MoveNot.run] at success
    cases h : MoveNot.step s with
    | none => simp [h] at success
    | some u =>
      rw [h] at success
      rw [run, step, h]
      exact ih u success

theorem run_of_mixed (n : Nat) (s t : State) (success : Mixed.run n s = some t) :
    run n s = some t :=
  run_of_movn n s t (MoveNot.run_of_mixed n s t success)

theorem step_of_shared {s t : State} (h : A64.step s = some t) : step s = some t := by
  rw [step, MoveNot.step, h]

/-- Check the two earlier rules miss before claiming any new decoding. -/
def Recognized (w : BitVec 32) (op : Op) : Prop :=
  decode w = none ∧ w.extractLsb' 23 9 ≠ 0x125#9 ∧ parse w = some op

theorem fetched {s : State} {w : BitVec 32} {op : Op}
    (h : Recognized w op) (fetch : s.code s.pc.toNat = some w) :
    step s = some (execute s op) := by
  simp only [step, MoveNot.step, A64.step, fetch, h.1, if_neg h.2.1, Option.bind_eq_bind,
    Option.bind_some, h.2.2, Option.map_some]

private theorem readField {n : Nat} (w : BitVec n) (hi lo : Nat) :
    field w.toNat hi lo = (w.extractLsb' lo (hi - lo + 1)).toNat := by
  rw [field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem notRet {n k : Nat} (hi : BitVec n) (lo : BitVec k)
    (h : hi.toNat ≠ 0xd65f / 2^k) : ((hi ++ lo).toNat == 0xd65f) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  apply h
  rw [← eq, ← Nat.shiftRight_eq_div_pow]
  have ext := congrArg BitVec.toNat (BitVec.extractLsb'_append_eq_left (a := hi) (b := lo))
  change ((hi ++ lo).toNat >>> k) % 2^n = hi.toNat at ext
  have bound : (hi ++ lo).toNat >>> k < 2^n := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos _),
      ← Nat.pow_add]
    exact (hi ++ lo).isLt
  exact (ext.symm.trans (Nat.mod_eq_of_lt bound))

local macro "checkWord" : tactic =>
  `(tactic| simp +ground (disch := decide) only [Recognized, decode, readField, parse,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, true_and, and_true, notRet])

theorem decode_br (rn : BitVec 32) :
    Recognized (Generated.br rn) (.branch false (reg rn)) := by
  rw [Layout.br]
  checkWord

theorem decode_blr (rn : BitVec 32) :
    Recognized (Generated.blr rn) (.branch true (reg rn)) := by
  rw [Layout.blr]
  checkWord

theorem decode_msub (d n m a : BitVec 32) :
    Recognized (Generated.msub d n m a) (.msub (reg d) (reg n) (reg m) (reg a)) := by
  rw [Layout.msub]
  checkWord

theorem decode_ubfm (d n r last : BitVec 32) :
    Recognized (Generated.ubfm64 d n r last)
      (.field false (reg d) (reg n) (r.setWidth 6) (last.setWidth 6)) := by
  rw [Layout.ubfm64]
  checkWord

theorem decode_sbfm (d n r last : BitVec 32) :
    Recognized (Generated.sbfm64 d n r last)
      (.field true (reg d) (reg n) (r.setWidth 6) (last.setWidth 6)) := by
  rw [Layout.sbfm64]
  checkWord

def encodeBinary (op : Binary) : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 :=
  match op with
  | .udiv => Generated.udiv
  | .sdiv => Generated.sdiv
  | .lsl => Generated.lslv
  | .lsr => Generated.lsrv
  | .asr => Generated.asrv
  | .ror => Generated.rorv

theorem decode_binary (op : Binary) (d n m : BitVec 32) :
    Recognized (encodeBinary op d n m) (.binary op (reg d) (reg n) (reg m)) := by
  cases op <;> simp only [encodeBinary, Layout.udiv, Layout.sdiv, Layout.lslv,
    Layout.lsrv, Layout.asrv, Layout.rorv] <;> checkWord

private theorem adrHigh {p : BitVec 8} (hi : BitVec 19) (h : p.msb = false) :
    (((p ++ hi).extractLsb' 11 (31 - 16 + 1)).toNat == 0xd65f) = false ∧
    (p ++ hi).extractLsb' 18 9 ≠ 0x125#9 := by
  have clear : (p ++ hi).getLsbD 26 = false := by
    rw [BitVec.getLsbD_append, if_neg (by decide)]
    exact h
  constructor
  · apply beq_eq_false_iff_ne.mpr
    intro eq
    have bad := congrArg (fun x : BitVec 16 => x.getLsbD 15) (BitVec.eq_of_toNat_eq
      (y := 0xd65f#16) eq)
    simp +ground at bad
    exact Bool.false_ne_true (clear.symm.trans bad)
  · intro eq
    have bad := congrArg (fun x : BitVec 9 => x.getLsbD 8) eq
    simp +ground at bad
    exact Bool.false_ne_true (clear.symm.trans bad)

private theorem adrFields (rd : BitVec 5) (hi : BitVec 19) (lo : BitVec 2) :
    Recognized (0#1 ++ lo ++ 16#5 ++ hi ++ rd) (.adr rd.toFin (hi ++ lo)) := by
  have small : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by decide
  rcases small lo with rfl | rfl | rfl | rfl <;> checkWord
  all_goals
    refine ⟨?_, (adrHigh hi rfl).2⟩
    apply if_neg
    simp only [Bool.and_eq_true]
    intro h
    have reject : ∀ p : BitVec 8, p.msb = false →
        (((p ++ hi).extractLsb' 11 16).toNat == 0xd65f) ≠ true :=
      fun p h => by rw [(adrHigh hi h).1]; decide
    exact reject _ (by decide) h.1.1

theorem decode_adr (d : BitVec 32) (delta : Word) :
    Recognized (Generated.adr d delta) (.adr (reg d) (delta.setWidth 21)) := by
  rw [Layout.adr]
  have join : (delta >>> 2).setWidth 19 ++ delta.setWidth 2 = delta.setWidth 21 := by
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := delta) (start₁ := 0) (len₁ := 2) (start₂ := 2) (len₂ := 19) rfl
  rw [← join]
  exact adrFields _ _ _

end Backend.Extra
