/* More common code that is correct. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

struct srv { int lfd; int cfd[4]; int n; int logfd; struct srv *next; };

void daemonize(void)
{
    int fd = open("/dev/null", O_RDWR);
    if (fd != -1) {
        dup2(fd, 0);
        dup2(fd, 1);
        dup2(fd, 2);
        if (fd > 2)
            close(fd);
    }
}

int connect_any(struct sockaddr *a, int n, char *b)
{
    int s = -1, i;
    for (i = 0; i < n; i++) {
        s = socket(AF_INET, SOCK_STREAM, 0);
        if (s < 0)
            continue;
        if (connect(s, &a[i], sizeof *a) < 0) {
            close(s);
            s = -1;
            continue;
        }
        break;
    }
    if (s < 0)
        return -1;
    write(s, b, 1);
    return s;
}

int serve(struct srv *s)
{
    char b[8];
    for (;;) {
        int c = accept(s->lfd, NULL, NULL);
        if (c < 0) {
            if (errno == EINTR)
                continue;
            break;
        }
        read(c, b, sizeof b);
        close(c);
    }
    close(s->lfd);
    return 0;
}

static int helper(int fd, char *b)
{
    ssize_t n = read(fd, b, 1);
    if (n <= 0) {
        close(fd);
        return n == 0 ? 0 : -1;
    }
    return 1;
}

int drain(int fd, char *b)
{
    int r;
    while ((r = helper(fd, b)) > 0)
        ;
    return r;
}

int drain_and_answer(int fd, char *b)
{
    if (helper(fd, b) != 1)
        return -1;
    write(fd, b, 1);
    close(fd);
    return 0;
}

int pair(char *b)
{
    int sv[2], r = -1;
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) < 0)
        return -1;
    switch (fork()) {
    case -1:
        goto out;
    case 0:
        close(sv[0]);
        read(sv[1], b, 1);
        _exit(0);
    default:
        close(sv[1]);
        sv[1] = -1;
        r = read(sv[0], b, 1);
    }
out:
    close(sv[0]);
    if (sv[1] != -1)
        close(sv[1]);
    return r;
}

void close_all(struct srv *s)
{
    struct srv *n;
    for (; s; s = n) {
        n = s->next;
        close(s->lfd);
        for (int i = 0; i < s->n; i++)
            close(s->cfd[i]);
        free(s);
    }
}

int reopen_log(struct srv *s, const char *p)
{
    if (s->logfd >= 0)
        close(s->logfd);
    s->logfd = open(p, O_WRONLY);
    if (s->logfd < 0)
        return -1;
    return write(s->logfd, "x", 1);
}

int by_result(const char *p, char *b)
{
    int err = 0;
    int fd = open(p, O_RDONLY);
    if (fd < 0)
        return -1;
    if (read(fd, b, 1) < 0) {
        close(fd);
        err = 1;
    }
    if (!err)
        close(fd);
    return err;
}

static int cached = -1;
int random_byte(char *b)
{
    if (cached == -1)
        cached = open("/dev/urandom", O_RDONLY);
    if (read(cached, b, 1) != 1) {
        close(cached);
        cached = -1;
        return -1;
    }
    return 0;
}

/* Tests that have nothing to do with the call. */
struct item { int verbose; int debug; char *text; int len; };
int put(struct item *i) { return i->text[i->len]; }
int p1(struct item *i) { if (i->debug) puts("1"); return put(i); }
int p2(struct item *i) { if (i->debug) puts("2"); return put(i); }
int p3(struct item *i) { if (i->debug) puts("3"); return put(i); }
int p4(struct item *i) { if (i->debug) puts("4"); return put(i); }
int p5(struct item *i) { if (i->debug) puts("5"); return put(i); }
int p6(struct item *i) { return put(i); }

/* The destructor and the function that only looks at a local object. */
int use_text(struct item *i) { i->len++; return i->text[0]; }
int u1(struct item *i) { if (!i->len) return 0; return use_text(i); }
int u2(struct item *i) { if (!i->len) return 0; return use_text(i); }
int u3(struct item *i) { if (!i->len) return 0; return use_text(i); }
int u4(struct item *i) { if (!i->len) return 0; return use_text(i); }
int u5(struct item *i) { if (!i->len) return 0; return use_text(i); }
void item_free(struct item *i) { use_text(i); free(i->text); free(i); }
int on_stack(char *t)
{
    struct item i = { 0, 0, t, 1 };
    return use_text(&i);
}
struct item *item_dup(struct item *o)
{
    struct item *i = malloc(sizeof *i);
    if (!i)
        return NULL;
    *i = *o;
    use_text(i);
    return i;
}
/* checked on every path, in two ways */
int u6(struct item *i, int k)
{
    if (k ? i->len == 3 : i->len > 7)
        return use_text(i);
    return 0;
}
int u7(struct item *i)
{
    int ok = i->len != 0;
    puts("u7");
    if (!ok)
        return 0;
    return use_text(i);
}
