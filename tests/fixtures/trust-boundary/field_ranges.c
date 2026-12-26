// A number in a structure is limited where it is stored, not where it is used.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static uint16_t number(const unsigned char *p) { return p[0] << 8 | p[1]; }

// Bytes from outside fill the cells. The numbers next to them are only
// constants, masked or compared values, and steps under a comparison.
struct rows {
    uint16_t used, left, kind;
    uint16_t sizes[8];
    uint8_t cells[8][16];
};

void rows_clear(struct rows *r, unsigned kind) {
    memset(r, 0, sizeof *r);
    r->left = 7;
    r->kind = kind & 7;
}

void rows_next(struct rows *r) {
    if (r->used < 8)
        r->used++;
    if (r->left > 0)
        r->left--;
}

void rows_add(struct rows *r, int bit) {
    if (r->used == 0)
        r->used = 1;
    uint8_t *cells = r->cells[r->used - 1];
    cells[r->sizes[r->used - 1] & 15] |= bit;
    r->sizes[r->used - 1]++;
    r->sizes[r->left]++;
    r->sizes[r->kind]++;
}

void rows_parse(struct rows *r, const char *text) {
    rows_clear(r, 1);
    for (; *text; text++) {
        if (*text == '/')
            rows_next(r);
        else
            rows_add(r, *text - '0');
    }
}

// The same, but one of the steps is not guarded.
struct loose {
    uint16_t used;
    uint16_t sizes[8];
    uint8_t cells[8][16];
};

void loose_next(struct loose *r) {
    if (r->used < 8)
        r->used++;
}

void loose_skip(struct loose *r) { r->used++; }

void loose_add(struct loose *r, int bit) {
    if (r->used == 0)
        r->used = 1;
    uint8_t *cells = r->cells[r->used - 1]; // EXPECT: trust-boundary
    cells[r->sizes[r->used - 1] & 15] |= bit; // EXPECT: trust-boundary
    r->sizes[r->used - 1]++; // EXPECT: trust-boundary
}

void loose_parse(struct loose *r, const char *text) {
    memset(r, 0, sizeof *r);
    for (; *text; text++) {
        if (*text == '/')
            loose_next(r);
        else if (*text == '+')
            loose_skip(r);
        else
            loose_add(r, *text - '0');
    }
}

void parse_both(int fd, struct rows *r, struct loose *l) {
    char text[64];
    ssize_t n = read(fd, text, sizeof text - 1);
    if (n < 0)
        return;
    text[n] = 0;
    rows_parse(r, text);
    loose_parse(l, text);
}

// Stored with care, but also read from outside as a whole.
struct image {
    uint32_t row;
    uint32_t col;
};

void image_reset(struct image *h, unsigned n) { h->row = n & 7; }

int image_load(int fd) {
    static int table[8];
    struct image *h = malloc(sizeof *h);
    if (!h || read(fd, h, sizeof *h) != sizeof *h)
        return -1;
    return table[h->row]; // EXPECT: trust-boundary
}

// Seen through a pointer to bytes.
struct view {
    uint32_t row;
};

void view_reset(struct view *v, unsigned n) { v->row = n & 7; }

int view_load(int fd) {
    static int table[8];
    static unsigned char bytes[64];
    if (read(fd, bytes, sizeof bytes) < 8)
        return -1;
    const struct view *v = (const struct view *)bytes;
    return table[v->row]; // EXPECT: trust-boundary
}

// Its address goes to a function that stores something else there.
struct lent {
    unsigned row;
    int cells[8];
};

static void fetch(unsigned *to, int fd) {
    unsigned char b[2];
    if (read(fd, b, sizeof b) == sizeof b)
        *to = number(b);
}

void lent_reset(struct lent *l, unsigned n) { l->row = n & 7; }

int lent_load(int fd) {
    struct lent l;
    memset(&l, 0, sizeof l);
    fetch(&l.row, fd);
    return l.cells[l.row]; // EXPECT: trust-boundary
}

// Handed to code that is not here, which may store anything.
struct handed {
    unsigned row;
};

int fill_elsewhere(struct handed *h, int fd);

void handed_reset(struct handed *h, unsigned n) { h->row = n & 7; }

int handed_load(int fd) {
    static int table[8];
    struct handed h;
    if (read(fd, &h.row, sizeof h.row) != sizeof h.row || fill_elsewhere(&h, fd))
        return -1;
    return table[h.row]; // EXPECT: trust-boundary
}

// Shares its memory with bytes from outside.
union packet {
    unsigned char bytes[8];
    struct parts {
        uint32_t row;
    } parts;
};

void packet_reset(union packet *p, unsigned n) { p->parts.row = n & 7; }

int packet_load(int fd) {
    static int table[8];
    union packet p;
    if (read(fd, &p, sizeof p) != sizeof p)
        return -1;
    return table[p.parts.row]; // EXPECT: trust-boundary
}
