/* Ways a freed pointer reaches a use. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct obj {
    int ref, flags;
    char *a, *b;
    struct obj *next, *prev;
    int n;
    struct obj *tab[8];
};

struct ctx {
    struct obj *cur;
    struct obj *list;
    char *err;
};
static struct obj *cache[8];
static struct obj *last;

static void obj_free(struct obj *o)
{
    if (!o)
        return;
    free(o->a);
    free(o->b);
    free(o);
}

/* 1 list walk after free */
void l1(struct ctx *c)
{
    struct obj *o;
    for (o = c->list; o; o = o->next) // EXPECT: lifetime
        obj_free(o);
}

/* 2 realloc stale alias */
int l2(char *p)
{
    char *q = p + 2;
    char *n = realloc(p, 100);
    if (!n)
        return -1;
    return *q; // EXPECT: lifetime
}

/* 3 return freed */
static char *mk(int x)
{
    char *p = malloc(4);
    if (!p)
        return NULL;
    if (x)
        free(p);
    return p;
}

int l3(void)
{
    char *p = mk(1);
    return p ? p[0] : 0; // EXPECT: lifetime
}

/* 4 out param freed on error */
static int get(char **out, int n)
{
    *out = malloc(n);
    if (!*out)
        return -1;
    if (n < 0) {
        free(*out);
        return -2;
    }
    return 0;
}

int l4(int n)
{
    char *p = NULL;
    int r = get(&p, n);
    if (r == -2)
        free(p); // EXPECT: lifetime
    return r;
}

/* 5 global cached then freed elsewhere */
static void remember(struct obj *o)
{
    last = o;
}

void l5(void)
{
    struct obj *o = calloc(1, sizeof *o);
    if (!o)
        return;
    remember(o);
    obj_free(o);
    if (last)
        last->flags = 1; // EXPECT: lifetime
}

/* 6 state stored in the container then freed */
int l6(struct ctx *c, struct obj *o)
{
    c->cur = o;
    obj_free(o);
    return c->cur->flags; // EXPECT: lifetime
}

/* 7 loop: conditional free then use next iteration */
void l7(int n)
{
    char *b = malloc(8);
    int i;
    if (!b)
        return;
    for (i = 0; i < n; i++) {
        b[0] = i; // EXPECT: lifetime
        if (i == 3)
            free(b);
    }
}

/* 8 fclose twice */
void l8(const char *p)
{
    FILE *f = fopen(p, "r");
    char b[9];
    if (!f)
        return;
    if (!fgets(b, 9, f))
        fclose(f);
    fclose(f); // EXPECT: lifetime
}

/* 9 bool return */
static int step(struct obj *o, int k)
{
    if (k > 9) {
        obj_free(o);
        return 0;
    }
    return 1;
}

int l9(struct obj *o, int k)
{
    if (!step(o, k))
        return o->flags; // EXPECT: lifetime
    return 0;
}

/* 10 ternary status */
static int tryit(struct ctx *c, int k)
{
    int rc = k > 3 ? -1 : 0;
    if (rc)
        free(c->err);
    return rc;
}

int l10(struct ctx *c, int k)
{
    int rc = tryit(c, k);
    if (rc) {
        puts(c->err); // EXPECT: lifetime
    }
    return rc;
}

/* 11 nested helper wrapper status passes through */
static int outer(struct ctx *c, int k)
{
    int rc = tryit(c, k);
    if (rc != 0)
        return rc;
    return 0;
}

void l11(struct ctx *c, int k)
{
    if (outer(c, k) < 0)
        free(c->err); // EXPECT: lifetime
}

/* 12 fn pointer */
void l12(struct obj *o)
{
    void (*f)(struct obj *) = obj_free;
    f(o);
    o->flags = 0; // EXPECT: lifetime
}
