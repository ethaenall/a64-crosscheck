// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>
#include <stdio.h>

extern void observe_bl(uint64_t flags, uint64_t output[6]);

int main(void) {
    int mismatch = 0;
    for (uint64_t flags = 0; flags < 16; ++flags) {
        // Input, NZCV before BL, at entry and after RET, link and target
        // displacements in bytes, linked instruction word. Zero is valid
        // for every flag sample, so poison every slot before each call.
        uint64_t row[7] = {flags};
        for (size_t j = 1; j < 7; ++j)
            row[j] = UINT64_MAX;
        observe_bl(flags, row + 1);

        const uint64_t nzcv = flags << 28;
        if (row[1] != nzcv || row[2] != nzcv || row[3] != nzcv ||
            row[4] != 4 || row[5] != 16 || row[6] != UINT64_C(0x94000004))
            mismatch = 1;
        if (fwrite(row, sizeof(row), 1, stdout) != 1)
            return 2;
    }
    if (fflush(stdout) || ferror(stdout))
        return 2;
    return mismatch;
}
