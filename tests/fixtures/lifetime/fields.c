/* Freed memory still reachable from objects that stay alive. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct conn {
    int fd;
    char *in;
    char *out;
    struct conn *peer;
};

static struct conn *current;
static char *banner;
static char *motd;
static char *title;

static void drop_buffers(struct conn *c)
{
    free(c->in);
    c->in = NULL;
    free(c->out);
}

static void flush(struct conn *c)
{
    if (c->out)
        c->out[0] = 0; // EXPECT: lifetime
}

void drop_then_flush(struct conn *c)
{
    drop_buffers(c);
    flush(c);
}

int cleared_field_is_fine(struct conn *c)
{
    drop_buffers(c);
    c->out = NULL;
    if (c->in)
        return c->in[0];
    return c->out == NULL;
}

/* The object is freed under a name the caller still has elsewhere. */
static void close_conn(struct conn *c)
{
    free(c->in);
    free(c->out);
    free(c);
}

int through_a_field(struct conn *c)
{
    struct conn *p = c->peer;
    close_conn(p);
    return c->peer->fd; // EXPECT: lifetime
}

int peer_reset(struct conn *c)
{
    close_conn(c->peer);
    c->peer = NULL;
    return c->fd;
}

/* A global keeps pointing at the object. */
static void end_current(void)
{
    close_conn(current); 
}

static int current_fd(void)
{
    return current->fd; // EXPECT: lifetime
}

int global_used_later(void)
{
    end_current();
    return current_fd();
}

/* Nobody is shown to use it, but it stays reachable. */
void drop_banner(void)
{
    free(banner); // EXPECT: lifetime
}

void print_banner(void)
{
    if (banner)
        puts(banner);
}

/* ---- safe ---- */

void drop_motd(void)
{
    free(motd);
    motd = NULL;
}

void set_title(const char *t)
{
    free(title);
    title = strdup(t);
}

static void drop_title(void)
{
    free(title);
}

void reset_title(void)
{
    drop_title();
    title = NULL;
}

void forget_buffers(struct conn *c)
{
    drop_buffers(c);
    memset(c, 0, sizeof *c);
}

void reopen(struct conn *c)
{
    drop_buffers(c);
    c->out = malloc(10);
    if (c->out)
        flush(c);
}

void whole_object(struct conn *c)
{
    drop_buffers(c);
    free(c);
}

/* An error path that leaves the field dangling in an object the caller owns. */
int refill(struct conn *c, int n)
{
    if (n > 100) {
        free(c->in); // EXPECT: lifetime
        return -1;
    }
    c->in[0] = 0;
    return 0;
}
