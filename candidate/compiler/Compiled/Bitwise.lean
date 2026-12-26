-- SPDX-License-Identifier: Apache-2.0
import Compiled.Caller

namespace Compiled
open A64

def xorWords : Array (BitVec 32) := #[
  0xd10303e9, 0xeb1c013f, 0x5400004a, 0x17fffeb5,
  0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xaa0003f1,
  0xaa0103e8, 0xca010000, 0x910003bf, 0xa8c17bfd,
  0xd65f03c0]

def andWords : Array (BitVec 32) := #[
  0xd10303e9, 0xeb1c013f, 0x5400004a, 0x17fffeb5,
  0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xaa0003f1,
  0xaa0103e8, 0x8a010000, 0x910003bf, 0xa8c17bfd,
  0xd65f03c0]

/-- Concrete entry frame, arbitrary input registers. Only the 13 words of
the called function are mapped. A trap or a missed fetch fails the run. -/
private def bitResult (words : Array (BitVec 32)) (x y : Word) :=
  let start : State := { callerStart with
    pc := fnPC
    regs := fun i => if i = 0 then x else if i = 1 then y else callerStart.regs i
    code := Mixed.imageAt fnPC.toNat words }
  (Mixed.run 12 start).map fun s => (s.regs 0, s.pc, s.sp, s.regs 29, s.regs 30)

private def back (value : Word) :=
  some (value, callerStart.regs 30, callerStart.sp, callerStart.regs 29, callerStart.regs 30)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem xor_correct (x y : Word) : bitResult xorWords x y = back (x ^^^ y) := by
  suffices bitResult xorWords x y = back (x ^^^ (y <<< 0)) by simpa only [BitVec.shiftLeft_zero] using this
  cbv

theorem and_correct (x y : Word) : bitResult andWords x y = back (x &&& y) := by
  suffices bitResult andWords x y = back (x &&& (y <<< 0)) by simpa only [BitVec.shiftLeft_zero] using this
  cbv
end Compiled
