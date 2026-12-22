// Two records in one connection: what was received, and what is to be sent.
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

struct record {
    unsigned char *data, *input;
    unsigned int length;
};
struct state {
    struct record in, out;
    unsigned char *packet;
};
struct conn {
    struct state *s;
    int fd;
};

int receive(struct conn *c) {
    struct record *r = &c->s->in;
    if (recv(c->fd, c->s->packet, 4096, 0) < 5)
        return -1;
    r->length = c->s->packet[3] << 8 | c->s->packet[4];
    r->data = r->input = c->s->packet + 5;
    return 0;
}

int prepare(struct conn *c, unsigned char *data) {
    struct record *r = &c->s->out;
    r->length = 32;
    r->data = r->input = data;
    return 0;
}

int echo(struct conn *c) {
    unsigned char *p = c->s->in.data, *out;
    unsigned int n = p[1] << 8 | p[2];
    out = malloc(n);
    if (!out)
        return -1;
    memcpy(out, p + 3, n); // EXPECT: trust-boundary
    return send(c->fd, out, n, 0);
}

int sent_length(struct conn *c) {
    static int sizes[64];
    return sizes[c->s->out.length];
}

int received_length(struct conn *c) {
    static int sizes[64];
    return sizes[c->s->in.length]; // EXPECT: trust-boundary
}

// Handed on by address: each caller means its own record.
static int size_class(const struct record *r) {
    static int classes[64];
    return classes[r->length];
}
static int size_class_in(const struct record *r) {
    static int classes[64];
    return classes[r->length]; // EXPECT: trust-boundary
}

int classes(struct conn *c) { return size_class(&c->s->out) + size_class_in(&c->s->in); }
