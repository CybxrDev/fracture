// `n - 1` for an unsigned `n` that may be 0.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static uint32_t count(FILE *f) {
    uint32_t n;
    if (fread(&n, sizeof n, 1, f) != 1 || n > 1000)
        return 0;
    return n;
}

long pairs(FILE *f) {
    uint32_t i, n = count(f);
    int *v = calloc(n, sizeof *v);
    long sum = 0;
    if (!v)
        return 0;
    for (i = 0; i < n - 1; i += 2) // EXPECT: trust-boundary
        sum += v[i] * v[i + 1];
    free(v);
    return sum;
}

long pairs_of_some(FILE *f) {
    uint32_t i, n = count(f);
    int *v = calloc(n, sizeof *v);
    long sum = 0;
    if (!v || n == 0)
        return 0;
    for (i = 0; i < n - 1; i += 2)
        sum += v[i] * v[i + 1];
    free(v);
    return sum;
}

// The sum cannot be too small.
long pairs_counted_up(FILE *f) {
    uint32_t i, n = count(f);
    int *v = calloc(n, sizeof *v);
    long sum = 0;
    if (!v)
        return 0;
    for (i = 0; i + 1 < n; i += 2)
        sum += v[i] * v[i + 1];
    free(v);
    return sum;
}

// -1 is less than any index.
long pairs_signed(FILE *f) {
    int i, n = count(f), *v = calloc(n, sizeof *v);
    long sum = 0;
    if (!v)
        return 0;
    for (i = 0; i < n - 1; i += 2)
        sum += v[i] * v[i + 1];
    free(v);
    return sum;
}

// The same as a length: 0 passes the check and becomes the largest number.
long body(FILE *f) {
    char packet[64], out[64];
    uint32_t n = count(f);
    if (n > sizeof packet || fread(packet, 1, sizeof packet, f) != sizeof packet)
        return -1;
    memcpy(out, packet + 1, n - 1); // EXPECT: trust-boundary
    return out[0];
}

long body_of_some(FILE *f) {
    char packet[64], out[64];
    uint32_t n = count(f);
    if (n < 1 || n > sizeof packet || fread(packet, 1, sizeof packet, f) != sizeof packet)
        return -1;
    memcpy(out, packet + 1, n - 1);
    return out[0];
}

// One unsigned comparison for each side: a negative number passes neither.
static const char *const names[20] = {"first"};

const char *option_name(int fd) {
    int option;
    if (read(fd, &option, sizeof option) != sizeof option)
        return NULL;
    if ((unsigned)option >= 236 && (unsigned)option <= 255)
        return names[option - 236];
    return "?";
}

// The lower limit is too low for the first name.
const char *wrong_option_name(int fd) {
    int option;
    if (read(fd, &option, sizeof option) != sizeof option)
        return NULL;
    if ((unsigned)option >= 230 && (unsigned)option <= 255)
        return names[option - 236]; // EXPECT: trust-boundary
    return "?";
}
