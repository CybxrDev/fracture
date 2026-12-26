// Buffers filled block by block, and counts that memory was allocated for.
#include <stdio.h>
#include <stdlib.h>

#define BLOCK 256

static int read_count(FILE *f) {
    int n;
    return fread(&n, sizeof n, 1, f) == 1 ? n : 0;
}

// After whole blocks, at most one is left.
long in_blocks(FILE *f) {
    char v[BLOCK];
    int i, j, n = read_count(f);
    long sum = 0;
    if (n <= 0)
        return 0;
    for (i = 0; i < n - BLOCK; i += BLOCK) {
        if (fread(v, 1, BLOCK, f) != BLOCK)
            return -1;
        sum += v[0];
    }
    if (n > i) {
        if (fread(v, 1, n - i, f) == 0)
            return -1;
        for (j = 0; j < n - i; j++)
            sum += v[j];
    }
    return sum;
}

// The blocks are larger than the buffer.
long in_large_blocks(FILE *f) {
    char v[BLOCK];
    int i, n = read_count(f);
    long sum = 0;
    if (n <= 0)
        return 0;
    for (i = 0; i < n - 2 * BLOCK; i += 2 * BLOCK)
        sum++;
    if (n > i && fread(v, 1, n - i, f) > 0) // EXPECT: trust-boundary
        sum += v[0];
    return sum;
}

static long fill(FILE *f, int *out, int n) {
    int v[BLOCK], i;
    if (n > BLOCK)
        return -1;
    if (fread(v, 1, n, f) == 0)
        return -1;
    for (i = 0; i < n; i++)
        out[i] = v[i];
    return n;
}

// Nobody gets memory for a negative number of elements.
long allocated(FILE *f) {
    int n = read_count(f), *out;
    long r;
    if (n > 1000)
        return 0;
    out = malloc(n * sizeof *out);
    r = out ? fill(f, out, n) : 0;
    free(out);
    return r;
}

static long fill_unasked(FILE *f, int *out, int n) {
    int v[BLOCK], i;
    if (n > BLOCK)
        return -1;
    if (fread(v, 1, n, f) == 0) // EXPECT: trust-boundary
        return -1;
    for (i = 0; i < n; i++)
        out[i] = v[i];
    return n;
}

long into_given(FILE *f, int *out) {
    return fill_unasked(f, out, read_count(f));
}

// The size of a block is in a variable, and `err` tells how the loop ended.
long in_sized_blocks(FILE *f) {
    const size_t size = sizeof(int);
    int v[BLOCK / sizeof(int)], err = 0;
    const size_t block = BLOCK / size;
    size_t i, j, n = read_count(f);
    long sum = 0;
    if (n <= block)
        return fread(v, size, n, f);
    for (i = 0; i < n - block; i += block) {
        if (fread(v, size, block, f) != block) {
            err = 1;
            break;
        }
        sum += v[0];
    }
    if (err == 0 && n > i) {
        if (fread(v, size, n - i, f) == 0)
            return -1;
        for (j = 0; j < n - i; j++)
            sum += v[j];
    }
    return sum;
}

// Goes on although the loop was left early, with more than a block to go.
long after_an_error(FILE *f) {
    char v[BLOCK];
    int err = 0;
    const size_t block = BLOCK;
    size_t i, n = read_count(f);
    if (n <= block)
        return fread(v, 1, n, f);
    for (i = 0; i < n - block; i += block) {
        if (fread(v, 1, block, f) != block) {
            err = 1;
            break;
        }
    }
    if (err == 1 && fread(v, 1, n - i, f) > 0) // EXPECT: trust-boundary
        return v[0];
    return err;
}
