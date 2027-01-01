// SPDX-License-Identifier: Apache-2.0
// Adapted from Ethan's functions.c in rattle-foundation/rattle #1553.
// One bounded input stream drives all three fixed images in lockstep.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern const uint32_t images[3][9], images_end[], resume_pc[];
extern void capture(uint64_t, uint64_t, uint64_t *, const uint32_t *, uint64_t);

int main(void) {
    uint64_t count;
    if (fread(&count, sizeof count, 1, stdin) != 1 || count == 0 || count > 65536)
        return 2;

    // Only this private pipe carries addresses. Input never supplies code or targets.
    const uint64_t header[] = {(uintptr_t)images, (uintptr_t)resume_pc};
    if ((uintptr_t)images_end - (uintptr_t)images != sizeof images ||
        fwrite(header, sizeof header, 1, stdout) != 1 ||
        fwrite(images, sizeof images, 1, stdout) != 1)
        return 2;

    for (uint64_t i = 0; i < count; ++i) {
        uint64_t in[3], rows[3][14];
        if (fread(in, sizeof in, 1, stdin) != 1 || in[2] > 15)
            return 2;
        memset(rows, 0xff, sizeof rows);
        for (size_t j = 0; j < 3; ++j)
            capture(in[0], in[1], rows[j], images[j], in[2] << 28);
        if (fwrite(rows, sizeof rows, 1, stdout) != 1)
            return 2;
    }
    return getchar() == EOF && feof(stdin) && !ferror(stdin) &&
           !fflush(stdout) && !ferror(stdout) ? 0 : 2;
}
