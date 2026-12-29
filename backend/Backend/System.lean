-- SPDX-License-Identifier: Apache-2.0
import Backend.Atomic

namespace Backend.System
open A64 Backend.Atomic

inductive Event where
  | nop | yieldHint | dmbISH | clear
  | svc (imm : BitVec 16)
  | brk (imm : BitVec 16)
  | udf (imm : BitVec 16)
  deriving DecidableEq

def parse (w : BitVec 32) : Option Event :=
  if w.extractLsb' 21 11 == 0 && w.extractLsb' 16 5 == 0 then some (.udf (w.extractLsb' 0 16))
  else if w.extractLsb' 21 11 == 0x6a0 && w.extractLsb' 0 5 == 1 then some (.svc (w.extractLsb' 5 16))
  else if w.extractLsb' 21 11 == 0x6a1 && w.extractLsb' 0 5 == 0 then some (.brk (w.extractLsb' 5 16))
  else if w == 0xd503201f then some .nop
  else if w == 0xd503203f then some .yieldHint
  else if w == 0xd5033bbf then some .dmbISH
  else if w == 0xd5033f5f then some .clear
  else none

-- Stop at synchronous exceptions. The caller sees the immediate and the
-- faulting PC. A fence is an event, not a claim about another observer.
def resume (s : State) (token : Token) : Event → Option (State × Token)
  | .nop | .yieldHint | .dmbISH => some (nextPc s, token)
  | .clear => some (nextPc s, none)
  | _ => none

def step (s : State) (token : Token) := (s.code s.pc.toNat >>= parse).map
  (fun event => (event, resume s token event))

theorem fixed :
    parse Generated.NOP = some .nop ∧ parse Generated.YIELD = some .yieldHint ∧
    parse Generated.DMB_ISH = some .dmbISH ∧ parse Generated.CLREX = some .clear := by decide +kernel

theorem dmb (s : State) (t : Token) (h : s.code s.pc.toNat = some Generated.DMB_ISH) :
    step s t = some (.dmbISH, some (nextPc s, t)) := by
  rw [step,h]; rfl

theorem clrex (s : State) (t : Token) (h : s.code s.pc.toNat = some Generated.CLREX) :
    step s t = some (.clear, some (nextPc s, none)) := by
  rw [step,h]; rfl

theorem traps (i : BitVec 32) :
    parse (Generated.svc i) = some (.svc (i.setWidth 16)) ∧
    parse (Generated.brk i) = some (.brk (i.setWidth 16)) ∧
    parse (Generated.udf i) = some (.udf (i.setWidth 16)) := by
  rw [Layout.svc, Layout.brk, Layout.udf]
  simp +ground (disch := decide) only [parse, Bool.false_and,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true, and_self]

theorem hints (s : State) (t : Token) :
    (s.code s.pc.toNat = some Generated.NOP → step s t = some (.nop, some (nextPc s, t))) ∧
    (s.code s.pc.toNat = some Generated.YIELD → step s t = some (.yieldHint, some (nextPc s, t))) := by
  constructor <;> intro h <;> rw [step,h] <;> rfl

theorem stop (s : State) (t : Token) (i : BitVec 32) :
    (s.code s.pc.toNat = some (Generated.svc i) → step s t = some (.svc (i.setWidth 16), none)) ∧
    (s.code s.pc.toNat = some (Generated.brk i) → step s t = some (.brk (i.setWidth 16), none)) ∧
    (s.code s.pc.toNat = some (Generated.udf i) → step s t = some (.udf (i.setWidth 16), none)) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> simp [step,h,traps,resume]

end Backend.System
