// Integers put together from bytes, with no visible source: the decoding is
// the evidence that the data comes from outside.
#include <arpa/inet.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define GET16(p, v) ((v) = ((unsigned)(p)[0] << 8) | (unsigned)(p)[1], (p) += 2)

struct msg {
    const unsigned char *data;
    size_t left;
};

// Allocated and copied with the same length: the copy reads past the input.
unsigned char *echo(struct msg *m) {
    const unsigned char *p = m->data;
    unsigned int n;
    unsigned char *out, *w;
    GET16(p, n);
    out = malloc(n + 3);
    if (!out)
        return NULL;
    w = out;
    *w++ = 1;
    memcpy(w, p, n); // EXPECT: trust-boundary
    return out;
}

unsigned char *echo_checked(struct msg *m) {
    const unsigned char *p = m->data;
    unsigned int n;
    unsigned char *out;
    GET16(p, n);
    if (n + 2 > m->left)
        return NULL;
    out = malloc(n + 3);
    if (!out)
        return NULL;
    memcpy(out, p, n);
    return out;
}

// A pointer walk, one byte at a time.
int walked(const unsigned char *p) {
    char name[64];
    unsigned int n;
    n = *p++ << 8;
    n |= *p++;
    memcpy(name, p, n); // EXPECT: trust-boundary
    return name[0];
}

int walked_checked(const unsigned char *p, const unsigned char *end) {
    char name[70000];
    unsigned int n;
    n = *p++ << 8;
    n |= *p++;
    if (n > (size_t)(end - p))
        return -1;
    memcpy(name, p, n);
    return name[0];
}

// Assembled in a loop.
int looped(const unsigned char *p) {
    char name[64];
    unsigned int n = 0;
    int i;
    for (i = 0; i < 4; i++)
        n = (n << 8) | p[i];
    memcpy(name, p + 4, n); // EXPECT: trust-boundary
    return name[0];
}

// Copied into an integer, then converted.
int copied(const unsigned char *p) {
    char name[64];
    uint32_t n;
    memcpy(&n, p, sizeof n);
    n = ntohl(n);
    memcpy(name, p + 4, n); // EXPECT: trust-boundary
    return name[0];
}

int punned(const unsigned char *p) {
    char name[64];
    uint32_t n = ntohl(*(const uint32_t *)p);
    memcpy(name, p + 4, n); // EXPECT: trust-boundary
    return name[0];
}

static uint32_t get32(const unsigned char *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

int through_a_helper(const unsigned char *p) {
    static int table[100];
    uint32_t i = get32(p);
    return table[i]; // EXPECT: trust-boundary
}

int through_a_helper_checked(const unsigned char *p) {
    static int table[100];
    uint32_t i = get32(p);
    if (i >= sizeof table / sizeof table[0])
        return 0;
    return table[i];
}

// Mixing bytes is not using them as a size: every index is masked.
unsigned int mix(const unsigned char *p, const unsigned int *key) {
    static const unsigned int box[256] = {1};
    uint32_t x = get32(p) ^ key[0];
    return box[x >> 24] ^ box[(x >> 16) & 0xff] ^ box[x & 0xff];
}

// Lengths that always fit.
int short_length(const unsigned char *p) {
    char name[256];
    unsigned int n = p[0];
    memcpy(name, p + 1, n);
    return name[0];
}

int from_the_program(void) {
    char name[64];
    static const char text[] = "hello";
    memcpy(name, text, sizeof text);
    return name[0];
}
