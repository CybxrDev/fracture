// Numbers out of the program's own tables are not input.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const uint8_t order[2][4] = {{0, 1, 2, 3}, {2, 0, 3, 1}};
static uint8_t never_written[4] = {3, 2, 1, 0};
static uint8_t loaded[4];

static uint32_t load(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

uint32_t mix(const uint8_t *block) {
    uint32_t m[4], a = 0;
    for (int i = 0; i < 4; i++)
        m[i] = load(block + 4 * i);
    a = a + m[order[1][0]];
    a = a + m[order[0][3]];
    a = a + m[never_written[2]];
    return a;
}

int from_file(FILE *f, const int *v) {
    int small[4] = {1, 2, 3, 4};
    if (fread(loaded, 1, sizeof loaded, f) != sizeof loaded)
        return -1;
    return small[loaded[1]]; // EXPECT: trust-boundary
}
