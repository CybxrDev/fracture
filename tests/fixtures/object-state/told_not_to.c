/* A callee closes, or uses, a descriptor only when told to. */
#include <unistd.h>

struct peer {
    int fd;
    int sent;
};

static int put(struct peer *p, const char *b, int n, int last)
{
    int r = write(p->fd, b, n);
    if (r > 0)
        p->sent += r;
    if (last)
        close(p->fd);
    return r;
}

/* passes the flag on */
static int put_line(struct peer *p, const char *b, int n, int last)
{
    if (n > 80)
        n = 80;
    return put(p, b, n, last);
}

int both(struct peer *p, const char *b)
{
    put(p, b, 4, 0);
    return write(p->fd, b, 1);
}

int both_badly(struct peer *p, const char *b)
{
    put(p, b, 4, 1);
    return write(p->fd, b, 1); // EXPECT: object-state
}

int lines(struct peer *p, const char *b)
{
    put_line(p, b, 4, 0);
    return write(p->fd, b, 1);
}

int lines_badly(struct peer *p, const char *b)
{
    put_line(p, b, 4, 1);
    return write(p->fd, b, 1); // EXPECT: object-state
}

static void end(struct peer *p, int say_so)
{
    if (say_so)
        write(p->fd, "bye", 3); // EXPECT: object-state
    p->sent = 0;
}

void quiet(struct peer *p)
{
    close(p->fd);
    end(p, 0);
}

void loud(struct peer *p)
{
    close(p->fd);
    end(p, 1);
}
