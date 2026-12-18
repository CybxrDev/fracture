// Finds a length in the buffer and leaves it in the structure.
#include "conn.h"

int header(struct conn *c) {
    unsigned char *p = c->rbuf;
    if (c->rlen < 4)
        return -1;
    c->body = (size_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
    c->body_at = p + 4;
    return 0;
}

int safe_header(struct conn *c) {
    unsigned char *p = c->rbuf;
    size_t n = p[0] << 8 | p[1];
    if (n > sizeof c->title)
        return -1;
    c->safe_body = n;
    c->body_at = p + 2;
    return 0;
}
