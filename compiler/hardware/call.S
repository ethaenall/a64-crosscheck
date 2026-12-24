// SPDX-License-Identifier: Apache-2.0
.text
.p2align 2
.globl _call_distance
_call_distance:
    sub sp, sp, #112
    stp x29, x30, [sp, #96]
    add x29, sp, #96
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    str x2, [sp]

    // Load nine distinct full-width sentinels. Probe the 192-byte frame
    // with 0..240 bytes of aligned headroom, exercising both equality and
    // strict unsigned comparison at the x28 stack limit.
    ldp x19, x20, [x2]
    ldp x21, x22, [x2, #16]
    ldp x23, x24, [x2, #32]
    ldp x25, x26, [x2, #48]
    ldr x27, [x2, #64]
    and x9, x0, #0xf0
    add x9, x9, #192
    sub sp, sp, x9
    str xzr, [sp]
    mov x28, sp
    add sp, sp, x9
    stp x28, x29, [x2, #72]
    mov x9, sp
    str x9, [x2, #88]

    bl _distance_body

    ldr x2, [sp]
    stp x19, x20, [x2, #96]
    stp x21, x22, [x2, #112]
    stp x23, x24, [x2, #128]
    stp x25, x26, [x2, #144]
    stp x27, x28, [x2, #160]
    mov x9, sp
    stp x29, x9, [x2, #176]

    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x27, x28, [sp, #80]
    ldp x29, x30, [sp, #96]
    add sp, sp, #112
    ret

    // Preserve the original overflow branch displacement without linking a
    // Rattle runtime. Reaching this trap always fails the hardware check.
    brk #0
    .space 1236, 0
.globl _distance_body
_distance_body:
#include <words.inc>
