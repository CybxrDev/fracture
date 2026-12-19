#include "noted.h"

#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct conn *conn_open(int fd, const char *peer)
{
    struct conn *c = malloc(sizeof *c);
    if (!c)
        return NULL;
    c->peer = strdup(peer);
    if (!c->peer) {
        free(c);
        return NULL;
    }
    c->fd = fd;
    return c;
}

int conn_send(struct conn *c, const char *text)
{
    size_t n = strlen(text);
    return write(c->fd, text, n) == (ssize_t)n ? 0 : -1;
}

/* Closes the connection. The caller still owns `c`. */
void conn_hang_up(struct conn *c)
{
    close(c->fd);
}
