-- SPDX-License-Identifier: Apache-2.0
import Mixed.Templates

/-! Evaluate the very definitions in the theorem on a recording's source
programs. Only the symbols and initial operands travel to Lean. -/

open A64 Mixed

namespace Bridge

private def line (input : IO.FS.Stream) : IO String := do
  let s ← input.getLine
  unless s.endsWith "\n" && s.utf8ByteSize ≤ 64 do
    throw (IO.userError "expected a complete line of at most 64 bytes")
  return (s.dropSuffix "\n").toString

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected decimal integer")
  unless n < 2^64 do throw (IO.userError "input too large")
  return n

def compare : IO Unit := do
  let input ← IO.getStdin
  let [size, count] := (← line input).splitOn " " | throw (IO.userError "invalid header")
  let programs ← number size
  let rows ← number count
  unless 0 < programs && programs ≤ 512 && 0 < rows && rows ≤ 4096 &&
      programs * rows ≤ 131072 do throw (IO.userError "invalid batch size")
  let mut steps := 0
  for i in [:programs] do
    let name ← line input
    let some ops := if name == "-" then some [] else name.toList.mapM symbol
      | throw (IO.userError "unknown symbol")
    unless !name.isEmpty && ops.length ≤ 48 && ops.count .call ≤ 32 do
      throw (IO.userError "invalid program length or depth")
    let code := String.intercalate " " ((emit ops).map fun w => toString w.toNat)
    IO.println s!"P {i+1} {code}"
    for j in [:rows] do
      let [a, b, flags] := (← line input).splitOn " " | throw (IO.userError "invalid input")
      let x ← number a
      let y ← number b
      let f ← number flags
      unless f < 16 do throw (IO.userError "invalid flags")
      let (r, out, n) := eval ops (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) (unpack f)
      IO.println s!"O {i+1} {j+1} {r.toNat} {pack out} {n}"
      steps := steps + n
  unless (← input.getLine).isEmpty do throw (IO.userError "trailing input")
  IO.println s!"END {programs} {programs * rows} {steps}"

end Bridge

def main : IO Unit := Bridge.compare
