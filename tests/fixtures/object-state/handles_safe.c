/* Correct uses of handles. */
#include <errno.h>
#include <fcntl.h>
#include <regex.h>
#include <string.h>
#include <unistd.h>

struct conn {
    int fd;
    int open;
    int n;
};

/* the sentinel tells everyone the descriptor is gone */
static void drop(struct conn *c)
{
    if (c->fd != -1) {
        close(c->fd);
        c->fd = -1;
    }
}

int drops(struct conn *c)
{
    drop(c);
    drop(c);
    return 0;
}

int sentinel(const char *p, char *b)
{
    int r = -1;
    int fd = open(p, O_RDONLY);
    if (fd < 0)
        return -1;
    if (read(fd, b, 4) != 4) {
        close(fd);
        fd = -1;
        goto out;
    }
    r = 0;
out:
    if (fd != -1)
        close(fd);
    return r;
}

/* a flag that goes with it */
static void shut(struct conn *c)
{
    if (c->open) {
        close(c->fd);
        c->open = 0;
    }
}

int flag(struct conn *c, char *b)
{
    shut(c);
    if (c->open)
        return read(c->fd, b, 1);
    shut(c);
    return 0;
}

int correlated(int fd, int keep, char *b)
{
    if (!keep)
        close(fd);
    b[0] = 0;
    if (keep)
        return read(fd, b, 1);
    return 0;
}

int retried(int fd)
{
    int r;
    do {
        r = close(fd);
    } while (r < 0 && errno == EINTR);
    return r;
}

int many(int *fds, int n)
{
    int i;
    for (i = 0; i < n; i++)
        close(fds[i]);
    for (i = 0; i < n; i++) {
        fds[i] = open("/dev/null", O_RDONLY);
        if (read(fds[i], &n, 1) < 0)
            return -1;
    }
    return 0;
}

int reopened(struct conn *c, const char *p, char *b)
{
    close(c->fd);
    c->fd = open(p, O_RDONLY);
    return read(c->fd, b, 1);
}

static int refresh(struct conn *c)
{
    c->fd = dup(0);
    return c->fd < 0 ? -1 : 0;
}

int reopened_by_helper(struct conn *c, char *b)
{
    close(c->fd);
    if (refresh(c) < 0)
        return -1;
    return read(c->fd, b, 1);
}

int replaced(int fd, int other, char *b)
{
    close(fd);
    if (dup2(other, fd) < 0)
        return -1;
    return read(fd, b, 1);
}

int in_child(int *p, char *b)
{
    if (fork() == 0) {
        close(p[0]);
        write(p[1], "x", 1);
        close(p[1]);
        _exit(0);
    }
    close(p[1]);
    read(p[0], b, 1);
    close(p[0]);
    return 0;
}

static int prepare(regex_t *re)
{
    return regcomp(re, "x", 0);
}

int by_helper(const char *s)
{
    regex_t re;
    int r;
    if (prepare(&re))
        return -1;
    r = regexec(&re, s, 0, NULL, 0);
    regfree(&re);
    return r;
}

int compiled_when_needed(const char *s, int want)
{
    regex_t re;
    int r = 0;
    if (want && regcomp(&re, "x", 0) != 0)
        return -1;
    if (want)
        r = regexec(&re, s, 0, NULL, 0);
    if (want)
        regfree(&re);
    return r;
}
