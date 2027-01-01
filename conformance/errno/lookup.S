// SPDX-License-Identifier: Apache-2.0
// Reassemble the seven map_errno instructions in the Foundation Darwin runtime.
// X0 = input, X1 = output buffer. X9 starts with a known sentinel, X10 holds it.
.text
.p2align 3
.globl _lookup
_lookup:
    mov x9, x2
    mov x10, x2
.p2align 3
#if SHIFT
    nop
#endif
.globl _lookup_body
_lookup_body:
    cmp x0, #107
#if EARLY
    b.hs Lneg
#else
    b.hi Lneg
#endif
    adr x9, Ltable
    b Lmap
Ltable:
#include "table.inc"
Lmap:
    add x9, x9, x0
#if SIGNED
    ldrsb x0, [x9]
#else
    ldrb w0, [x9]
#endif
Lneg:
    neg x0, x0
.globl _lookup_end
_lookup_end:
    mrs x11, nzcv
    str x0, [x1]
    str x11, [x1, #8]
    adr x12, Ltable
    sub x12, x9, x12
    cmp x9, x10
    csel x9, x10, x12, eq
    str x9, [x1, #16]
    ret
