-- SPDX-License-Identifier: Apache-2.0
import Compiled.Caller
import Compiled.Distance

namespace Compiled
open A64

/-- Replay a linked main with its own constants and BL displacement. The
verifier requires the same 26 callee words at every observed BL target. -/
def observedStart (caller : Array (BitVec 32)) (target : Word) : State :=
  { callerStart with code := fun a =>
    if a < target.toNat then Mixed.imageAt mainPC.toNat caller a
    else Mixed.imageAt target.toNat fnWords a }

structure Observation where
  target : Word
  x : Word
  y : Word
  link : Word
  resumed : Word
  difference : Word
  returned : Word
  status : Word
  sp : Word
  fp : Word
  lr : Word
  saved : Word × Word × Word × Word
  deriving DecidableEq

/-- Observe the call, the first RET and the final RET separately. A missed
fetch, an undecodable instruction or a wrong destination fails the check. -/
def observe (caller : Array (BitVec 32)) (target : Word) (before inside after : Nat) :
    Option Observation := do
  let callee ← Mixed.run before (observedStart caller target)
  let back ← Mixed.run inside callee
  let done ← Mixed.run after back
  return ⟨callee.pc, callee.regs 0, callee.regs 1, callee.regs 30, back.pc, back.regs 0,
          done.pc, done.regs 0, done.sp, done.regs 29, done.regs 30,
          done.regs 19, done.regs 20, done.regs 21, done.regs 22⟩

def expected (target x y resume status : Word) : Option Observation :=
  some ⟨target, x, y, resume, resume, BitVec.ofNat 64 (distance x y),
    callerStart.regs 30, status, callerStart.sp, callerStart.regs 29, callerStart.regs 30,
    callerStart.regs 19, callerStart.regs 20, callerStart.regs 21, callerStart.regs 22⟩

end Compiled
