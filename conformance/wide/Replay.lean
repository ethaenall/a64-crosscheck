-- SPDX-License-Identifier: Apache-2.0
import Verification

/-! Replay the native comparison and translation probe in the Foundation model.
X0 already holds the test input. This executable check accepts every unsigned
64-bit pattern, independently of the smaller domain of the return theorem. -/

open A64

namespace WideReplay

def inputs : List Nat :=
  let edges := (List.range 52).flatMap fun j =>
    let n := 2^(12+j)
    [n-1, n, n+1, n+106, n+107, n+108]
  List.range 4096 ++ edges.filter (· ≥ 4096) ++ [2^64-1]

def sentinel : Word := 0x859c11a11ea3b117

def nzcv (f : Flags) : Nat :=
  f.n.toNat * 2^31 + f.z.toNat * 2^30 + f.c.toNat * 2^29 + f.v.toNat * 2^28

def body (bs : List (BitVec 8)) := (bs.drop 4).take 256

-- Both the table and the CMP are 0 or 4 modulo 8. Supply only executable
-- words to instruction fetch and only the 216 table bytes to data reads.
def image (bs : List (BitVec 8)) (alignment : Nat) : State :=
  let base := 4096 + alignment
  let code := (Darwin.Write.pack bs).toArray
  let bytes := bs.toArray
  { pc := BitVec.ofNat 64 base
    sp := 8192
    regs := fun _ => 0
    code := fun a =>
      if a ≥ base ∧ a % 4 = 0 ∧ (a < base + 16 ∨ a ≥ base + 232) then
        code[(a - base) / 4]?
      else none
    mem := fun a => if base + 16 ≤ a ∧ a < base + 232 then bytes[a - base]? else none }

-- Infer the path from the actual PC. No expected branch condition is used.
def execute (start : State) (input : Nat) : Option (Nat × State) := do
  let s := { start with
    regs := fun i => if i = 0 then BitVec.ofNat 64 input else if i = 9 then sentinel else 0 }
  let stop := start.pc + 256
  let v ← run 4 s
  if v.pc == stop then return (4, v)
  let w ← run 5 v
  guard (w.pc == stop)
  return (9, w)

def emit (eftype alignment : Nat) (name : String) (bs : List (BitVec 8)) : IO Unit := do
  let start := image bs alignment
  let bytes := String.intercalate " " (bs.map fun b => toString b.toNat)
  IO.println s!"image {eftype} {alignment} {name} {bytes}"
  for input in inputs do
    let some (steps, y) := execute start input
      | throw (IO.userError s!"model failed at {eftype} {alignment} {name} {input}")
    let x9 := if y.regs 9 == sentinel then sentinel else y.regs 9 - (start.pc + 16)
    IO.println s!"{input} {steps} {(y.regs 0).toNat} {nzcv y.flags} {x9.toNat}"

def family (eftype : Nat) (source other : List (BitVec 8)) : IO Unit := do
  let bytes := body source
  for a in [0, 4] do
    emit eftype a "clean" bytes
    emit eftype a "early" (bytes.set 4 0xa2)
    emit eftype a "narrow" (bytes.set 243 0x39)
    emit eftype a "stale" (body other)
    emit eftype a "offset" (bytes.set 249 4)

end WideReplay

def main : IO Unit := do
  WideReplay.family 1103 Legacy.measured Current.measured
  WideReplay.family 134 Current.measured Legacy.measured
