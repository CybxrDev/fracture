/* A callee frees on some paths. Whether the caller can tell decides. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct msg {
    char *buf;
    size_t len;
    int kind;
};

/* Frees the buffer when it fails, and leaves the pointer there. */
static int parse(struct msg *m, const char *in)
{
    int ret = -1;
    if (in[0] != '{') {
        free(m->buf);
        goto out;
    }
    m->kind = in[1];
    ret = 0;
out:
    return ret;
}

int caller_cleans_up_too(const char *in)
{
    struct msg m;
    m.buf = malloc(100);
    if (parse(&m, in) < 0) {
        free(m.buf); // EXPECT: lifetime
        return -1;
    }
    free(m.buf);
    return 0;
}

int ignores_the_result(const char *in)
{
    struct msg m;
    int c;
    m.buf = calloc(1, 100);
    parse(&m, in);
    c = m.buf[0]; // EXPECT: lifetime
    return c;
}

static void msg_free(struct msg *m)
{
    if (m == NULL)
        return;
    if (m->buf)
        free(m->buf); // EXPECT: lifetime
    free(m);
}

int cleanup_function(const char *in)
{
    struct msg *m = calloc(1, sizeof *m);
    int r;
    if (!m)
        return -1;
    m->buf = malloc(100);
    r = parse(m, in);
    if (r != 0)
        goto fail;
    puts(m->buf);
fail:
    msg_free(m);
    return r;
}

/* The caller cannot learn which path ran. */
static void trim(char *s, size_t max)
{
    if (strlen(s) > max)
        free(s);
}

void cannot_tell(char *s)
{
    trim(s, 10);
    s[0] = 0; // EXPECT: lifetime
}

/* Takes the pointer over, but not when it fails. */
static int add(char **slot, char *s)
{
    if (*slot) {
        free(s);
        return 0;
    }
    *slot = s;
    return 1;
}

int wrong_side(char **slot)
{
    char *s = strdup("x");
    if (!s)
        return -1;
    if (!add(slot, s)) {
        puts(s); // EXPECT: lifetime
        free(s);
    }
    return 0;
}

/* ---- safe ---- */

int uses_only_on_success(const char *in)
{
    struct msg m;
    m.buf = malloc(100);
    if (parse(&m, in) < 0)
        return -1;
    m.buf[0] = 0;
    free(m.buf);
    return 0;
}

int stored_result(const char *in)
{
    struct msg m;
    int rc;
    m.buf = calloc(1, 100);
    rc = parse(&m, in);
    if (rc == 0)
        puts(m.buf);
    if (rc != -1)
        free(m.buf);
    return rc;
}

/* Frees on failure as well, but says so by clearing the field. */
static int parse_and_clear(struct msg *m, const char *in)
{
    if (in[0] != '{') {
        free(m->buf);
        m->buf = NULL;
        return -1;
    }
    return 0;
}

int cleared(const char *in)
{
    struct msg *m = calloc(1, sizeof *m);
    int r;
    if (!m)
        return -1;
    m->buf = malloc(100);
    r = parse_and_clear(m, in);
    msg_free(m);
    return r;
}

int right_side(char **slot)
{
    char *s = strdup("x");
    if (!s)
        return -1;
    if (add(slot, s))
        puts(s);
    return 0;
}

int single_exit(const char *in)
{
    char *a = NULL, *b = NULL;
    int r = -1;
    a = malloc(10);
    if (!a)
        goto out;
    b = malloc(10);
    if (!b)
        goto out;
    a[0] = b[0] = in[0];
    r = 0;
out:
    free(a);
    free(b);
    return r;
}
