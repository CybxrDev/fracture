// A handle keeps a pointer to what its own clean-up freed. Things that happen
// in between, and a global stream that may be closed too, do not hide that.
#include <stdio.h>
#include <stdlib.h>

struct pool {
    int busy;
    char *name;
};

struct handle {
    struct pool *own;
    const char *log;
    FILE *err;
};

typedef int (*putter)(int c, void *to);

static int to_stream(int c, void *to)
{
    return fputc(c, (FILE *)to);
}

/* `to` is the address of a pointer into a string. */
static int to_string(int c, void *to)
{
    char **at = (char **)to;
    **at = (char)c;
    (*at)++;
    return c;
}

static void print(putter put, void *to, const char *text)
{
    while (*text)
        put(*text++, to);
}

void format(char *out, const char *text)
{
    print(to_string, &out, text);
}

static void pool_free(struct pool *p, const char *log)
{
    FILE *f = stdout;
    int own = 0;

    if (log) {
        f = fopen(log, "w");
        own = 1;
    }
    if (f) {
        print(to_stream, f, "closed");
        print(to_stream, stdout, "closed");
        if (own)
            fclose(f);
    }
    free(p->name);
    free(p);
}

static void trace(struct handle *h, const char *text)
{
    fputs(text, stdout);
    if (h->own)
        h->own->busy = 1; // EXPECT: lifetime
    fputs(text, h->err);
    if (h->own)
        h->own->busy = 0;
}

void handle_close(struct handle *h)
{
    if (h->own)
        pool_free(h->own, h->log);
    trace(h, "closing");
    free(h);
}

void handle_close_and_forget(struct handle *h)
{
    if (h->own) {
        pool_free(h->own, h->log);
        h->own = NULL;
    }
    trace(h, "closing");
    free(h);
}

/* ---- one call frees a global and something of the caller's ---- */

char *last_name;

static void pool_drop(struct pool *p)
{
    free(last_name);
    free(p);
}

void handle_drop(struct handle *h)
{
    pool_drop(h->own);
    puts(last_name); // EXPECT: lifetime
    h->own->busy = 0; // EXPECT: lifetime
}

void handle_drop_and_forget(struct handle *h)
{
    pool_drop(h->own);
    last_name = NULL;
    h->own = NULL;
    if (last_name)
        puts(last_name);
    if (h->own)
        h->own->busy = 0;
}
