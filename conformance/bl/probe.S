// SPDX-License-Identifier: Apache-2.0
// observe_bl(nzcv, output). Only the low four input bits are used.
// Record the live instruction word and call-relative offsets, never addresses.
.text
.p2align 2
#ifdef __APPLE__
.private_extern _observe_bl
_observe_bl:
#else
.globl observe_bl
.hidden observe_bl
.type observe_bl, %function
observe_bl:
#endif
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adr x4, 1f
    ldr w8, [x4]
    str x8, [x1, #40]
    lsl x0, x0, #28
    msr nzcv, x0
    mrs x3, nzcv
    str x3, [x1]
1:
    bl 2f
    mrs x7, nzcv
    str x7, [x1, #16]
    b 3f
2:
    // ADR preserves flags and reads the PC at the branch destination.
    adr x6, .
    mrs x5, nzcv
    str x5, [x1, #8]
    sub x6, x6, x4
    str x6, [x1, #32]
    sub x6, x30, x4
    str x6, [x1, #24]
#ifdef CLEAR_Z_BEFORE_RETURN
    // Only the control callee alters Z, after recording the entry flags.
    bic x5, x5, #0x40000000
    msr nzcv, x5
#endif
    ret
3:
    ldp x29, x30, [sp], #16
    ret
#ifndef __APPLE__
.size observe_bl, .-observe_bl
.section .note.GNU-stack,"",%progbits
#endif
