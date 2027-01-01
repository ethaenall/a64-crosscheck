// SPDX-License-Identifier: Apache-2.0
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

struct registers {
    uint64_t before[12], after[12];  // x19 through x29, then SP
};

extern uint64_t call_distance(uint64_t, uint64_t, struct registers *);

int main(void) {
    uint64_t triple[3];
    size_t count = 0;
    while (fread(triple, sizeof triple, 1, stdin) == 1) {
        struct registers regs = {0};
        for (unsigned i = 0; i < 9; ++i)
            regs.before[i] = triple[0] + UINT64_C(0x9e3779b97f4a7c15) * (i + 1);
        uint64_t result = call_distance(triple[0], triple[1], &regs);
        if (result != triple[2]) {
            fprintf(stderr, FUNCTION_NAME "(%" PRIu64 ", %" PRIu64 ") returned %" PRIu64
                    ", expected %" PRIu64 "\n", triple[0], triple[1], result, triple[2]);
            return 1;
        }
        for (unsigned i = 0; i < 12; ++i) {
            if (regs.before[i] != regs.after[i]) {
                if (i == 11)
                    fprintf(stderr, "case %zu changed SP\n", count);
                else
                    fprintf(stderr, "case %zu changed x%u\n", count, i + 19);
                return 2;
            }
        }
        ++count;
    }
    if (ferror(stdin))
        return 3;
    printf("%zu\n", count);
    return 0;
}
