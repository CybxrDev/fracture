// A length decoded from a record. In one program part the record can be
// traced to a socket, in the other nothing says where it comes from.
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

struct stream;
struct driver {
    int (*pull)(struct stream *, char *, int);
};
struct stream {
    const struct driver *driver;
    int fd;
};
struct conn {
    struct stream *in;
    unsigned char *buffer;
    unsigned char *packet;
    unsigned char *body;
    unsigned int length;
};

static int socket_pull(struct stream *s, char *to, int n) { return recv(s->fd, to, n, 0); }
static const struct driver sockets = {socket_pull};

void use_socket(struct stream *s, int fd) {
    s->driver = &sockets;
    s->fd = fd;
}

static int stream_read(struct stream *s, void *to, int n) {
    if (!s->driver || !s->driver->pull)
        return -1;
    return s->driver->pull(s, to, n);
}

int fill(struct conn *c) {
    int n = stream_read(c->in, c->buffer, 4096);
    c->packet = c->buffer;
    return n;
}

int next_record(struct conn *c) {
    if (fill(c) < 5)
        return -1;
    c->length = c->packet[3] << 8 | c->packet[4];
    c->body = c->packet + 5;
    return 0;
}

int answer(struct conn *c, int fd) {
    unsigned char *p = c->body, *out;
    unsigned int n = p[1] << 8 | p[2];
    out = malloc(n);
    if (!out)
        return -1;
    memcpy(out, p + 3, n); // EXPECT: trust-boundary
    return send(fd, out, n, 0);
}

int answer_checked(struct conn *c, int fd) {
    unsigned char *p = c->body, *out;
    unsigned int n = p[1] << 8 | p[2];
    if (n + 3 > c->length)
        return -1;
    out = malloc(n);
    if (!out)
        return -1;
    memcpy(out, p + 3, n);
    return send(fd, out, n, 0);
}

struct other {
    unsigned char *body;
};

int answer_unknown(struct other *o, int fd) {
    unsigned char *p = o->body, *out;
    unsigned int n = p[1] << 8 | p[2];
    out = malloc(n);
    if (!out)
        return -1;
    memcpy(out, p + 3, n); // EXPECT: trust-boundary
    return send(fd, out, n, 0);
}
