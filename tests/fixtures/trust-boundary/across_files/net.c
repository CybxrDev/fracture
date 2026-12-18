// Reads from the network. Nothing here says who parses it.
#include "conn.h"
#include <stdlib.h>
#include <sys/socket.h>

static long pull(int fd, void *to, size_t n) { return recv(fd, to, n, 0); }

int fill(struct conn *c) {
    long got;
    if (!c->rbuf) {
        c->rcap = 4096;
        c->rbuf = malloc(c->rcap);
        if (!c->rbuf)
            return -1;
    }
    got = pull(c->fd, c->rbuf, c->rcap);
    if (got < 0)
        return -1;
    c->rlen = got;
    return 0;
}
