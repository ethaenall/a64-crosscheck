-- SPDX-License-Identifier: Apache-2.0
-- One bit per operand tuple. This checks that the full decoder accepts the
-- instruction, not whether an exclusive store with a lost reservation writes.
import Backend.Machine

open A64 Backend

def main : IO Unit := do
  for size in [:4] do
    let mut bits := ByteArray.empty
    for status in [:32] do
      for data in [:32] do
        for base in [:32] do
          let inst := Atomic.emit .stlxr (BitVec.ofNat 2 size) (BitVec.ofNat 32 status)
            (BitVec.ofNat 32 data) (BitVec.ofNat 32 base)
          let s : State := {
            pc := 0, regs := fun _ => 0, sp := 0
            flags := Mixed.unpack 0
            code := fun _ => some inst, mem := fun _ => none }
          let ok := (Machine.step (Machine.initial s)).isSome
          bits := bits.push (if ok then 49 else 48)
    IO.println (String.fromUTF8! bits)
