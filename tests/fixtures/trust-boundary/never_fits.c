// A record must have one length, which is or is not that of the destination.
#include <string.h>

struct data {
    unsigned char *base;
    unsigned int length;
};
struct node {
    unsigned short preference;
    unsigned char id[8];
};
struct whole {
    unsigned char id[10];
};

int fill(struct data *d, unsigned char *p) {
    d->length = p[0] << 8 | p[1];
    d->base = p + 2;
    return 0;
}

int to_node(struct data *d, struct node *n) {
    if (d->length != 10)
        return -1;
    n->preference = d->base[0] << 8 | d->base[1];
    memcpy(n->id, d->base, d->length); // EXPECT: trust-boundary
    return 0;
}

int to_whole(struct data *d, struct whole *w) {
    if (d->length != 10)
        return -1;
    memcpy(w->id, d->base, d->length);
    return 0;
}
