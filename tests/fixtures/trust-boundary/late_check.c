// Checks for overflow that come before and after the multiplication.
#include <limits.h>
#include <stdint.h>
#include <stdio.h>

static uint32_t next(FILE *f) {
    uint32_t n;
    return fread(&n, sizeof n, 1, f) == 1 ? n : 0;
}

uint32_t cells(FILE *f, int dims) {
    uint32_t total = 1, n;
    for (; dims > 0; dims--) {
        n = next(f);
        if (n == 0)
            return 0;
        total *= n;
        if (total > UINT_MAX / n) // EXPECT: trust-boundary
            return 0;
    }
    return total;
}

uint32_t cells_in_time(FILE *f, int dims) {
    uint32_t total = 1, n;
    for (; dims > 0; dims--) {
        n = next(f);
        if (n == 0)
            return 0;
        if (total > UINT_MAX / n)
            return 0;
        total *= n;
    }
    return total;
}

// Always the same factor: what passes has room for the next round.
uint32_t power(FILE *f, int times) {
    uint32_t total = 1, n = next(f);
    if (n == 0)
        return 0;
    for (; times > 0; times--) {
        total *= n;
        if (total > UINT_MAX / n)
            return 0;
    }
    return total;
}

// Another factor is still to come.
uint32_t volume(uint32_t w, uint16_t h, uint32_t d) {
    uint32_t area = (uint16_t)w * h;
    if (d == 0 || area > UINT_MAX / d)
        return 0;
    return area * d;
}

// Two halves fit into the whole.
uint64_t wide(uint32_t w, uint32_t h) {
    uint64_t area = (uint64_t)w * h;
    if (h == 0 || area > UINT_MAX / h)
        return 0;
    return area;
}
