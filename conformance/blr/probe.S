// SPDX-License-Identifier: Apache-2.0
// Adapted from Ethan's arm64-model/oracle/observe.S and functions.py in
// rattle-foundation/rattle #1553. Also sample X0, X1 and raw NZCV before
// the call. Saad Fikri suggested the matching BL .+4 control below.
#ifdef __APPLE__
#define NAME(x) _##x
#define EXPORT(x) .private_extern NAME(x)
#else
#define NAME(x) x
#define EXPORT(x) .globl x ; .hidden x
#endif

.text
.p2align 2
// capture(x, y, record, image, nzcv). The fixed images preserve X19 and X20.
EXPORT(capture)
NAME(capture):
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    stp x19, x20, [sp, #-16]!
    mov x19, x2
    mov x20, sp
    mov x16, #0x1553  // Unaligned, so distinct from every callee.
    str x16, [x19, #96]
    msr nzcv, x4
    mrs x6, nzcv
    adr x5, 1f
    stp x0, x1, [x19]
    stp x6, x20, [x19, #16]
    stp x29, x5, [x19, #32]
    blr x3
1:
EXPORT(resume_pc)
NAME(resume_pc):
    mrs x6, nzcv
    mov x5, sp
    stp x0, x1, [x19, #48]
    stp x6, x5, [x19, #64]
    stp x29, x30, [x19, #80]
    str x16, [x19, #104]
    mov sp, x20
    ldp x19, x20, [sp], #16
    ldp x29, x30, [sp], #16
    ret

// Three consecutive nine-word images. ADR always targets the local leaf.
// In the last image BL jumps to the return site, leaving the leaf unexecuted.
EXPORT(images)
NAME(images):
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adr x16, 1f
    blr x16
    add x0, x0, x1
    ldp x29, x30, [sp], #16
    ret
1:  add x0, x0, x30
    ret

    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adr x30, 1f
    blr x30
    add x0, x0, x1
    ldp x29, x30, [sp], #16
    ret
1:  add x0, x0, x30
    ret

    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adr x30, 1f
    bl 2f
2:  add x0, x0, x1
    ldp x29, x30, [sp], #16
    ret
1:  add x0, x0, x30
    ret
EXPORT(images_end)
NAME(images_end):
#ifndef __APPLE__
.section .note.GNU-stack,"",%progbits
#endif
