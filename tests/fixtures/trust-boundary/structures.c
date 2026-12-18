// Untrusted values that travel through structures, getters and callbacks.
#include <arpa/inet.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct buf {
    unsigned char *data;
    size_t off, size;
};
struct state {
    char name[64];
    uint32_t index;
};

int fill(struct buf *b, int fd) {
    ssize_t n;
    b->data = malloc(9000);
    if (!b->data)
        return -1;
    n = read(fd, b->data, 9000);
    if (n < 0)
        return -1;
    b->size = n;
    return 0;
}

static uint32_t next32(struct buf *b) {
    uint32_t v;
    memcpy(&v, b->data + b->off, 4);
    b->off += 4;
    return ntohl(v);
}

int name(struct buf *b, struct state *s) {
    uint32_t n = next32(b);
    memcpy(s->name, b->data + b->off, n); // EXPECT: trust-boundary
    return 0;
}

int store_index(struct buf *b, struct state *s) {
    s->index = next32(b);
    return 0;
}

int use_index(struct state *s) {
    static int table[8];
    return table[s->index]; // EXPECT: trust-boundary
}

int as_signed(struct buf *b) {
    char t[100];
    int n = (int)next32(b);
    if (n > (int)sizeof t)
        return -1;
    memcpy(t, b->data, n); // EXPECT: trust-boundary
    return t[0];
}

struct ops {
    int (*handle)(struct state *, const unsigned char *, size_t);
};
static int handle(struct state *s, const unsigned char *p, size_t n) {
    memcpy(s->name, p, n); // EXPECT: trust-boundary
    return 0;
}
static const struct ops ops = {handle};

int dispatch(struct buf *b, struct state *s) { return ops.handle(s, b->data, next32(b)); }

// Sent back without looking at how much came in.
int send_back(int fd, struct buf *b) {
    uint32_t n = next32(b);
    return write(fd, b->data + b->off, n); // EXPECT: trust-boundary
}
