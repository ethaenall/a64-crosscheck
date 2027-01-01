// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>
#include <stdio.h>
extern void lookup(uint64_t value, uint64_t *buffer, uint64_t sentinel);
int main(void) {
    uint64_t input;
    while (fread(&input, sizeof input, 1, stdin) == 1) {
        uint64_t row[3] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
        lookup(input, row, UINT64_C(0x859c11a11ea3b117));
        if (fwrite(row, sizeof row, 1, stdout) != 1) return 2;
    }
    return ferror(stdin) || fflush(stdout);
}
