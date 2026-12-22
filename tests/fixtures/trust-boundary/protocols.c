// Two protocols fill the same field. Each reader is shown its own.
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

struct conn {
    unsigned char *data;
    int fd;
};

static int a_record(struct conn *c) {
    return recv(c->fd, c->data, 4096, 0) < 5 ? -1 : 0;
}

static int b_record(struct conn *c) {
    return recvfrom(c->fd, c->data, 4096, 0, 0, 0) < 9 ? -1 : 0;
}

static unsigned char *a_answer(struct conn *c) {
    unsigned char *p = c->data, *out;
    unsigned int n = p[1] << 8 | p[2];
    out = malloc(n);
    if (out)
        memcpy(out, p + 3, n); // EXPECT: trust-boundary
    return out;
}

static unsigned char *b_answer(struct conn *c) {
    unsigned char *p = c->data, *out;
    unsigned int n = p[1] << 8 | p[2];
    out = malloc(n);
    if (out)
        memcpy(out, p + 3, n); // EXPECT: trust-boundary
    return out;
}

unsigned char *a_read(struct conn *c) {
    return a_record(c) == 0 ? a_answer(c) : NULL;
}

unsigned char *b_read(struct conn *c) {
    return b_record(c) == 0 ? b_answer(c) : NULL;
}
