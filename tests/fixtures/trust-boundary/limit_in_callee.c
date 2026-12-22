/* The limit is a field of a parameter that only the callee has. */
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

struct transfer {
    size_t block;
    size_t left;
    struct transfer *next;
};

static struct transfer *all;

int add(int fd, size_t block)
{
    struct transfer *t = malloc(sizeof *t);
    size_t left;

    if (t == NULL)
        return -1;
    if (recv(fd, &left, sizeof left, 0) != (ssize_t)sizeof left) {
        free(t);
        return -1;
    }
    t->left = left;
    t->block = block;
    t->next = all;
    all = t;
    return 0;
}

static size_t piece(char *packet, struct transfer *t)
{
    size_t n = t->left;

    packet[0] = 1;
    if (n > t->block)
        n = t->block;
    return n;
}

void serve(char *out)
{
    char packet[64];
    struct transfer *t;

    for (t = all; t != NULL; t = t->next) {
        size_t n = piece(packet, t);
        memcpy(out, packet, n); // EXPECT: trust-boundary
    }
}

void serve_limited(char *out)
{
    char packet[64];
    struct transfer *t;

    for (t = all; t != NULL; t = t->next) {
        size_t n = piece(packet, t);
        if (n > sizeof packet)
            return;
        memcpy(out, packet, n);
    }
}
