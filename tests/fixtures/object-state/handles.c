/* Handles with a known life cycle. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <regex.h>
#include <signal.h>
#include <stdio.h>
#include <termios.h>
#include <unistd.h>

struct conn {
    int fd;
    int open;
    char buf[64];
};

/* plain use after close */
int read_after(const char *p, char *b)
{
    int fd = open(p, O_RDONLY);
    if (fd < 0)
        return -1;
    close(fd);
    return read(fd, b, 4); // EXPECT: object-state
}

/* the error path closes, and so does the common exit */
int twice(const char *p, char *b)
{
    int r = -1;
    int fd = open(p, O_RDONLY);
    if (fd < 0)
        return -1;
    if (read(fd, b, 4) != 4) {
        close(fd);
        goto out;
    }
    r = 0;
out:
    close(fd); // EXPECT: object-state
    return r;
}

/* a copy of the descriptor */
int by_copy(struct conn *c, char *b)
{
    int s = c->fd;
    close(s);
    return write(c->fd, b, 1); // EXPECT: object-state
}

/* wrappers and a field */
static void conn_drop(struct conn *c)
{
    if (c->fd >= 0)
        close(c->fd); // EXPECT: object-state
}

static int conn_put(struct conn *c, const char *b)
{
    return write(c->fd, b, 1); // EXPECT: object-state
}

int through_wrappers(struct conn *c)
{
    conn_drop(c);
    return conn_put(c, "x");
}

int wrapped_twice(struct conn *c, int bad)
{
    if (bad)
        conn_drop(c);
    c->open = 0;
    conn_drop(c);
    return 0;
}

/* closed by the callee only when it fails */
static int greet(int fd)
{
    if (write(fd, "hi", 2) != 2) {
        close(fd);
        return -1;
    }
    return 0;
}

int caller_closes_again(int fd)
{
    if (greet(fd) < 0) {
        close(fd); // EXPECT: object-state
        return -1;
    }
    return 0;
}

int caller_knows(int fd)
{
    if (greet(fd) < 0)
        return -1;
    close(fd);
    return 0;
}

/* objects that live in place */
int match_after_free(const char *s)
{
    regex_t re;
    int r;
    if (regcomp(&re, "a", 0) != 0)
        return -1;
    r = regexec(&re, s, 0, NULL, 0);
    regfree(&re);
    if (r)
        r = regexec(&re, s, 0, NULL, 0); // EXPECT: object-state
    return r;
}

int never_compiled(const char *s)
{
    regex_t re;
    return regexec(&re, s, 0, NULL, 0); // EXPECT: object-state
}

static int run_it(const regex_t *re, const char *s)
{
    return regexec(re, s, 0, NULL, 0); // EXPECT: object-state
}

int never_compiled_wrapped(const char *s)
{
    regex_t re;
    return run_it(&re, s);
}

int compiled(const char *s)
{
    regex_t re;
    int r;
    if (regcomp(&re, "a", 0) != 0)
        return -1;
    r = run_it(&re, s);
    regfree(&re);
    return r;
}

int destroyed_lock(pthread_mutex_t *m)
{
    pthread_mutex_destroy(m);
    return pthread_mutex_lock(m); // EXPECT: object-state
}

int raw_modes(int fd)
{
    struct termios t;
    t.c_cflag = 0;
    if (tcgetattr(fd, &t) < 0)
        return -1;
    return tcsetattr(fd, TCSANOW, &t);
}

int never_opened(char *b)
{
    int fd;
    return read(fd, b, 1); // EXPECT: object-state
}
