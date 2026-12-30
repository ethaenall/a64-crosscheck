-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge
import Backend.Bytes

/-! Single-thread data effects on aligned, untagged, mapped storage.
An exclusive token can be lost between instructions. No scheduler,
cache coherence or cross-thread memory ordering is assumed here. -/
namespace Backend.Atomic
open A64 Backend.Bridge

inductive Kind where
  | ldaddal | ldclral | ldeoral | ldsetal | ldsmaxal | ldsminal | ldumaxal | lduminal | swpal
  | casal | stlxr | ldar | stlr | ldaxr

structure Op where
  kind : Kind
  size : BitVec 2
  rs : Fin 32
  rt : Fin 32
  rn : Fin 32

def emit (k : Kind) (w : BitVec 2) (r t n : BitVec 32) :=
  match k with
  | .ldaddal => Generated.ldaddal w r t n
  | .ldclral => Generated.ldclral w r t n
  | .ldeoral => Generated.ldeoral w r t n
  | .ldsetal => Generated.ldsetal w r t n
  | .ldsmaxal => Generated.ldsmaxal w r t n
  | .ldsminal => Generated.ldsminal w r t n
  | .ldumaxal => Generated.ldumaxal w r t n
  | .lduminal => Generated.lduminal w r t n
  | .swpal => Generated.swpal w r t n
  | .casal => Generated.casal w r t n
  | .stlxr => Generated.stlxr w r t n
  | .ldar => Generated.ldar w t n
  | .stlr => Generated.stlr w t n
  | .ldaxr => Generated.ldaxr w t n

def source (k : Kind) (r : BitVec 32) : Fin 32 :=
  match k with
  | .ldar | .stlr | .ldaxr => 31
  | _ => reg r

def parse (w : BitVec 32) : Option Op :=
  let tag := w.extractLsb' 21 9
  let tail := w.extractLsb' 12 4
  let r := w.extractLsb' 16 5
  let mk := fun k => some (Op.mk k (w.extractLsb' 30 2) r.toFin
    (w.extractLsb' 0 5).toFin (w.extractLsb' 5 5).toFin)
  if tag == 0x1c7 && w.extractLsb' 10 2 == 0 then
    if tail == 0 then mk .ldaddal
    else if tail == 1 then mk .ldclral
    else if tail == 2 then mk .ldeoral
    else if tail == 3 then mk .ldsetal
    else if tail == 4 then mk .ldsmaxal
    else if tail == 5 then mk .ldsminal
    else if tail == 6 then mk .ldumaxal
    else if tail == 7 then mk .lduminal
    else if tail == 8 then mk .swpal
    else none
  else if w.extractLsb' 10 6 != 63 then none
  else if tag == 0x47 then mk .casal
  else if tag == 0x40 then mk .stlxr
  else if r != 31 then none
  else if tag == 0x46 then mk .ldar
  else if tag == 0x44 then mk .stlr
  else if tag == 0x42 then mk .ldaxr
  else none

local macro "atomicFields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [parse, source, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true])

set_option maxHeartbeats 1000000 in
theorem decode_atomic (k : Kind) (w : BitVec 2) (r t n : BitVec 32) :
    parse (emit k w r t n) = some ⟨k,w,source k r,reg t,reg n⟩ := by
  cases k <;> simp only [emit,
    Layout.ldaddal, Layout.ldclral, Layout.ldeoral, Layout.ldsetal, Layout.ldsmaxal,
    Layout.ldsminal, Layout.ldumaxal, Layout.lduminal, Layout.swpal, Layout.casal,
    Layout.stlxr, Layout.ldar, Layout.stlr, Layout.ldaxr] <;> atomicFields

abbrev Token := Option (Word × BitVec 2)

def count (w : BitVec 2) := 2^w.toNat
def trim (w : BitVec 2) (x : Word) : Word := (x.setWidth (count w * 8)).setWidth 64

def load (s : State) (addr : Word) (w : BitVec 2) : Word :=
  (Bytes.load s.mem addr.toNat (count w)).setWidth 64

def store (s : State) (addr : Word) (w : BitVec 2) (x : Word) : State :=
  {nextPc s with mem := Bytes.store s.mem addr.toNat x (count w)}

def update (k : Kind) (w : BitVec 2) (old x : Word) : Word :=
  let a := old.setWidth (count w * 8)
  let b := x.setWidth (count w * 8)
  let v := match k with
    | .ldaddal => a + b
    | .ldclral => a &&& ~~~b
    | .ldeoral => a ^^^ b
    | .ldsetal => a ||| b
    | .ldsmaxal => if a.slt b then b else a
    | .ldsminal => if a.slt b then a else b
    | .ldumaxal => if a < b then b else a
    | .lduminal => if a < b then a else b
    | _ => b
  v.setWidth 64

-- Keep field decoding total for emitted words. STLXR status overlapping
-- a source is constrained unpredictable. Register 31 denotes SP as a
-- base and the zero register as a status or data operand.
def allowed (op : Op) : Bool :=
  match op.kind with
  | .stlxr => op.rs != op.rt && (op.rn == 31 || op.rs != op.rn)
  | _ => true

def execute (s : State) (token : Token) (op : Op) (_ : allowed op = true) : State × Token :=
  let a := readRegSP s op.rn
  let w := op.size
  let x := readReg s op.rs
  let y := readReg s op.rt
  let old := load s a w
  match op.kind with
  | .ldar => (writeReg (nextPc s) op.rt old, token)
  | .ldaxr => (writeReg (nextPc s) op.rt old, some (a,w))
  | .stlr => (store s a w y, none)
  | .stlxr =>
    if token == some (a,w) then (writeReg (store s a w y) op.rs 0, none)
    else (writeReg (nextPc s) op.rs 1, none)
  | .casal =>
    let t := if old == trim w x then store s a w y else nextPc s
    (writeReg t op.rs old, none)
  | k => (writeReg (store s a w (update k w old x)) op.rt old, none)

def step (s : State) (token : Token) : Option (State × Token) := do
  let op ← s.code s.pc.toNat >>= parse
  if h : allowed op = true then some (execute s token op h) else none

theorem step_atomic (s : State) (token : Token) (k : Kind) (w : BitVec 2) (r t n : BitVec 32)
    (ok : allowed ⟨k,w,source k r,reg t,reg n⟩ = true)
    (h : s.code s.pc.toNat = some (emit k w r t n)) :
    step s token = some (execute s token ⟨k,w,source k r,reg t,reg n⟩ ok) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_atomic, dif_pos ok]

-- Check aliases after masking to five bits, for all four widths.
example (s : State) (token : Token) (w : BitVec 2) (r t n : BitVec 32)
    (alias : reg r = reg t ∨ (reg n ≠ 31 ∧ reg r = reg n))
    (h : s.code s.pc.toNat = some (emit .stlxr w r t n)) : step s token = none := by
  have bad : allowed ⟨.stlxr,w,source .stlxr r,reg t,reg n⟩ ≠ true := by
    simp only [allowed, source]
    rcases alias with v | ⟨base, same⟩
    · rw [v, bne_self_eq_false, Bool.false_and]; decide
    · rw [same, bne_self_eq_false, beq_eq_false_iff_ne.mpr base,
        Bool.false_or, Bool.and_false]; decide
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_atomic, dif_neg bad]

example : allowed ⟨.stlxr,3,31,6,31⟩ = true ∧ allowed ⟨.stlxr,3,31,31,6⟩ = false ∧
    allowed ⟨.stlxr,3,5,6,6⟩ = true := by decide +kernel

theorem reload (s : State) (a x : Word) (w : BitVec 2) :
    load (store s a w x) a w = trim w x := by
  unfold load store trim
  rw [Bytes.reload (by first | left; rfl | right; rfl)]

theorem adjacent (s : State) (a x : Word) (w : BitVec 2) (i : Nat)
    (outside : i < a.toNat ∨ a.toNat + count w ≤ i) :
    Bytes.get (store s a w x).mem i = Bytes.get s.mem i := by
  unfold store
  rw [Bytes.store_effect (by first | left; rfl | right; rfl), if_neg (by omega)]

private theorem written (s : State) (r : Fin 32) (v : Word) :
    (writeReg s r v).mem = s.mem ∧ (r ≠ 31 → (writeReg s r v).regs r = v) := by
  unfold writeReg
  split
  · rename_i h
    exact ⟨rfl, fun bad => False.elim (bad (Fin.ext (eq_of_beq h)))⟩
  · exact ⟨rfl, fun _ => if_pos rfl⟩

def exchange : Kind → Bool
  | .ldaddal | .ldclral | .ldeoral | .ldsetal | .ldsmaxal | .ldsminal | .ldumaxal
  | .lduminal | .swpal => true
  | _ => false

private theorem allowed_exchange (k : Kind) (w : BitVec 2) (r t n : Fin 32)
    (h : exchange k = true) : allowed ⟨k,w,r,t,n⟩ = true := by
  cases k <;> first | rfl | contradiction

theorem read_modify_write (s : State) (token : Token) (k : Kind) (w : BitVec 2)
    (r t n : Fin 32) (valid : exchange k = true) :
    let a := readRegSP s n
    let old := load s a w
    let u := (execute s token ⟨k,w,r,t,n⟩ (allowed_exchange k w r t n valid)).1
    (t ≠ 31 → u.regs t = old) ∧ load u a w = trim w (update k w old (readReg s r)) := by
  have eq : (execute s token ⟨k,w,r,t,n⟩ (allowed_exchange k w r t n valid)).1 =
      writeReg (store s (readRegSP s n) w
        (update k w (load s (readRegSP s n) w) (readReg s r))) t (load s (readRegSP s n) w) := by
    cases k <;> first | rfl | contradiction
  dsimp only
  rw [eq]
  refine ⟨(written ..).2, ?_⟩
  unfold load
  rw [(written ..).1]
  exact reload s _ _ w

theorem release_acquire (s : State) (token : Token) (w : BitVec 2) (t d n : Fin 32)
    (valid : d ≠ 31) :
    let u := execute s token ⟨.stlr,w,31,t,n⟩ rfl
    let v := execute u.1 u.2 ⟨.ldar,w,31,d,n⟩ rfl
    v.1.regs d = trim w (readReg s t) := by
  exact ((written (nextPc (store s (readRegSP s n) w (readReg s t))) d
    (load (store s (readRegSP s n) w (readReg s t)) (readRegSP s n) w)).2 valid).trans
      (reload s _ _ w)

theorem cas_effect (s : State) (token : Token) (w : BitVec 2) (r t n : Fin 32) :
    let a := readRegSP s n
    let old := load s a w
    let u := (execute s token ⟨.casal,w,r,t,n⟩ rfl).1
    (r ≠ 31 → u.regs r = old) ∧
    load u a w = if old == trim w (readReg s r) then trim w (readReg s t) else old := by
  dsimp only [execute]
  refine ⟨(written ..).2, ?_⟩
  split
  · unfold load
    rw [(written ..).1]
    exact reload s _ _ w
  · unfold load
    rw [(written ..).1]
    rfl

theorem exclusive (s : State) (w : BitVec 2) (n t r : Fin 32) (valid : r ≠ 31)
    (ok : allowed ⟨.stlxr,w,r,t,n⟩ = true) :
    let a := readRegSP s n
    let u := execute s (some (a,w)) ⟨.stlxr,w,r,t,n⟩ ok
    u.1.regs r = 0 ∧ load u.1 a w = trim w (readReg s t) ∧ u.2 = none := by
  simp only [execute, beq_self_eq_true, if_true]
  refine ⟨(written ..).2 valid, ?_, trivial⟩
  unfold load
  rw [(written ..).1]
  exact reload s _ _ w

theorem lost (s : State) (w : BitVec 2) (n t r : Fin 32) (valid : r ≠ 31)
    (ok : allowed ⟨.stlxr,w,r,t,n⟩ = true) :
    let u := execute s none ⟨.stlxr,w,r,t,n⟩ ok
    u.1.regs r = 1 ∧ u.1.mem = s.mem ∧ u.2 = none :=
  ⟨(written (nextPc s) r 1).2 valid, (written (nextPc s) r 1).1, rfl⟩

theorem signed_boundary :
    update .ldsminal 0 0x80 0x7f = 0x80 ∧ update .lduminal 0 0x80 0x7f = 0x7f ∧
    update .ldsmaxal 1 0x8000 1 = 1 ∧ update .ldumaxal 1 0x8000 1 = 0x8000 ∧
    update .ldaddal 2 0xffffffff 1 = 0 := by decide +kernel

end Backend.Atomic
