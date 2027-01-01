// SPDX-License-Identifier: Apache-2.0
// X0 already holds the errno. Only the instructions between the labels
// belong to the probe. The wrapper supplies a sentinel and observes X9.
.text
.p2align 3
.globl _lookup
_lookup:
    mov x9, x2
    mov x10, x2
#if SHIFT
    nop
#endif
.globl _lookup_body
_lookup_body:
    cmp x0, #107
#if EARLY
    b.hs Lfallback
#else
    b.hi Lfallback
#endif
    adr x9, Ltable
    b Llookup
Ltable:
#include "table.inc"
Llookup:
    add x9, x9, x0
    add x9, x9, x0
#if NARROW
    ldrb w0, [x9]
#else
    ldrh w0, [x9]
#endif
    b Lnegative
Lfallback:
#if OFFSET
    add x0, x0, #1025
#else
    add x0, x0, #1024
#endif
Lnegative:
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
