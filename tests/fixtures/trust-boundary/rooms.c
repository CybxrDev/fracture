// Lengths that were checked in more than one step, or on some paths only.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct num {
    uint32_t *d;
    int top, max;
};

static uint32_t get32(const unsigned char *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static struct num *grow(struct num *r, int n) {
    if (n > r->max) {
        uint32_t *d = realloc(r->d, n * sizeof *d);
        if (!d)
            return NULL;
        r->d = d;
        r->max = n;
    }
    return r;
}

// There was room, or room was made: `top` is right in both cases.
int set(struct num *r, const unsigned char *p) {
    int n = get32(p) / 4 + 1;
    if ((n <= r->max ? r : grow(r, n)) == NULL)
        return -1;
    r->top = n;
    return 0;
}

static uint32_t at(const uint32_t *d, int i) { return d[i]; }

uint32_t last(struct num *r) { return at(r->d, r->top - 1); }

struct wide {
    uint32_t *d;
    int top, max;
};

// Room is made in another object.
int set_other(struct wide *w, struct num *r, const unsigned char *p) {
    int n = get32(p) / 4 + 1;
    if ((n <= r->max ? r : grow(r, n)) == NULL)
        return -1;
    w->top = n;
    return 0;
}

static uint32_t at_other(const uint32_t *d, int i) {
    return d[i]; // EXPECT: trust-boundary
}

uint32_t last_other(struct wide *w) { return at_other(w->d, w->top - 1); }

// `n` fits into `size`, and `size` into what is left.
int nested(const unsigned char *p, const unsigned char *end, unsigned char *out) {
    unsigned size = p[0] << 8 | p[1], n = p[2] << 8 | p[3];
    p += 4;
    if (p + size > end || n > size)
        return -1;
    memcpy(out, p, n);
    return 0;
}

int nested_unchecked(const unsigned char *p, unsigned char *out) {
    unsigned size = p[0] << 8 | p[1], n = p[2] << 8 | p[3];
    p += 4;
    if (n > size)
        return -1;
    memcpy(out, p, n); // EXPECT: trust-boundary
    return 0;
}
