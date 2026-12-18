/* Common code that is correct. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <regex.h>
#include <stdatomic.h>

struct obj {
    _Atomic int ref;
    int flags;
    char *a, *b, *c, *d;
    struct obj *parent, *next;
    void (*dtor)(struct obj *);
    int n;
    char **vec;
};

struct ctx {
    struct obj *cur;
    struct obj *list;
    char *err;
    int own;
    char buf[64];
    char *big;
    FILE *fp;
};
static struct ctx g;
static struct ctx *gp;

/* atomics */
void obj_unref(struct obj *o)
{
    if (atomic_fetch_sub(&o->ref, 1) != 1)
        return;
    free(o->a);
    free(o->b);
    free(o);
}

int q1(struct obj *o)
{
    obj_unref(o);
    return o->flags;
}

/* small buffer optimisation */
int q2(struct ctx *c, size_t n)
{
    char *p = c->buf;
    int r;
    if (n > 64) {
        p = malloc(n);
        if (!p)
            return -1;
    }
    memset(p, 0, n);
    r = p[0];
    if (p != c->buf)
        free(p);
    return r + c->buf[1];
}

/* many optional fields */
void obj_clear(struct obj *o)
{
    if (o->a)
        free(o->a);
    if (o->b)
        free(o->b);
    if (o->c)
        free(o->c);
    if (o->d)
        free(o->d);
    o->a = o->b = o->c = o->d = NULL;
}

int q3(struct obj *o)
{
    obj_clear(o);
    if (o->a)
        return o->a[0];
    return o->flags;
}

/* set error string */
void set_err(struct ctx *c, const char *m)
{
    free(c->err);
    c->err = m ? strdup(m) : NULL;
}

int q4(struct ctx *c)
{
    set_err(c, "x");
    set_err(c, "y");
    return c->err ? c->err[0] : 0;
}

/* vector */
void q5(struct obj *o)
{
    int i;
    for (i = 0; i < o->n; i++)
        free(o->vec[i]);
    free(o->vec);
    o->vec = NULL;
    o->n = 0;
}

void q5b(struct obj *o)
{
    while (o->n > 0)
        free(o->vec[--o->n]);
    free(o->vec);
    free(o);
}

/* recursion */
void tree(struct obj *o)
{
    if (!o)
        return;
    tree(o->next);
    tree(o->parent);
    free(o);
}

/* error unwinding with returned obj */
struct obj *mk(const char *s)
{
    struct obj *o = calloc(1, sizeof *o);
    if (!o)
        return NULL;
    o->a = strdup(s);
    if (!o->a)
        goto e;
    o->b = strdup(s);
    if (!o->b)
        goto e;
    return o;
e:
    free(o->a);
    free(o->b);
    free(o);
    return NULL;
}

int q6(void)
{
    struct obj *o = mk("x");
    int n;
    if (!o)
        return -1;
    n = o->a[0];
    free(o->a);
    free(o->b);
    free(o);
    return n;
}

/* consume: frees the object always, returns status */
int consume(struct obj *o)
{
    int r = o->flags;
    obj_clear(o);
    free(o);
    return r;
}

int q7(void)
{
    struct obj *o = mk("x");
    int r;
    if (!o)
        return -1;
    r = consume(o);
    o = NULL;
    if (o)
        consume(o);
    return r;
}

/* read loop with getline */
int q8(FILE *f)
{
    char *line = NULL;
    size_t n = 0;
    int k = 0;
    while (getline(&line, &n, f) > 0) {
        k += line[0];
    }
    free(line);
    line = NULL;
    n = 0;
    while (getline(&line, &n, f) > 0)
        k++;
    free(line);
    return k;
}

/* retry loop */
int q9(int n)
{
    char *p;
    int i;
    for (i = 0; i < n; i++) {
        p = malloc(4);
        if (!p)
            continue;
        if (p[0]) {
            free(p);
            continue;
        }
        p[1] = 1;
        free(p);
    }
    return 0;
}

/* list advance with prev */
void q10(struct ctx *c, int f)
{
    struct obj *o, *n, *prev = NULL;
    for (o = c->list; o; o = n) {
        n = o->next;
        if (o->flags == f) {
            if (prev)
                prev->next = n;
            else
                c->list = n;
            free(o);
        } else
            prev = o;
    }
}

/* doubly linked removal */
void q11(struct ctx *c, struct obj *o)
{
    if (o->parent)
        o->parent->next = o->next;
    else
        c->list = o->next;
    if (o->next)
        o->next->parent = o->parent;
    free(o);
}

/* current pointer reset */
void q12(struct ctx *c, struct obj *o)
{
    if (c->cur == o)
        c->cur = NULL;
    free(o);
}

/* take ownership out */
char *take(struct obj *o)
{
    char *s = o->a;
    o->a = NULL;
    return s;
}

void q13(struct obj *o)
{
    char *s = take(o);
    free(s);
    if (o->a)
        puts(o->a);
}

/* swap */
void q14(struct obj *o)
{
    char *old = o->a;
    o->a = strdup(old);
    free(old);
    if (o->a)
        puts(o->a);
}

/* global singletons */
int q15_init(void)
{
    gp = calloc(1, sizeof *gp);
    return gp ? 0 : -1;
}

void q15_fini(void)
{
    if (!gp)
        return;
    free(gp->big);
    free(gp);
    gp = NULL;
}

int q15(void)
{
    q15_fini();
    if (q15_init())
        return -1;
    return gp->own;
}

/* struct copy save/restore */
int q16(struct ctx *c)
{
    struct ctx save = *c;
    free(c->big);
    *c = save;
    c->big = NULL;
    return c->own;
}

/* flags in field */
void q17(struct ctx *c)
{
    if (c->own)
        free(c->big);
    c->own = 0;
}

/* fclose */
int q18(const char *p)
{
    FILE *f = fopen(p, "r");
    char b[4];
    if (!f)
        return -1;
    if (!fgets(b, 4, f)) {
        fclose(f);
        return -1;
    }
    fclose(f);
    return b[0];
}

int q19(struct ctx *c)
{
    if (c->fp) {
        fclose(c->fp);
        c->fp = NULL;
    }
    return 0;
}

/* destructor pointer */
static void d1(struct obj *o)
{
    free(o->a);
    free(o);
}

void q20(struct obj *o)
{
    o->dtor = d1;
}

void q21(struct obj *o)
{
    if (o->dtor)
        o->dtor(o);
    else
        free(o);
}

/* alloc fail inside loop w/ cleanup */
char **q22(int n)
{
    char **v = calloc(n, sizeof *v);
    int i;
    if (!v)
        return NULL;
    for (i = 0; i < n; i++) {
        v[i] = strdup("a");
        if (!v[i])
            goto bad;
    }
    return v;
bad:
    while (--i >= 0)
        free(v[i]);
    free(v);
    return NULL;
}

/* double-checked freed flag */
int q23(char *p, int n)
{
    int freed = 0;
    if (n > 3) {
        free(p);
        freed = 1;
    }
    if (n > 5 && freed)
        return 1;
    if (freed)
        return 2;
    return p[0];
}

/* static local cache */
const char *q24(const char *s)
{
    static char *last;
    free(last);
    last = strdup(s);
    return last;
}

/* ring removal */
void q25(struct obj *o)
{
    o->parent->next = o->next;
    o->next->parent = o->parent;
    free(o);
}

void q26(struct ctx *c)
{
    while (c->list) {
        struct obj *o = c->list;
        q11(c, o);
    }
}

/* ownership result */
int give(struct ctx *c, struct obj *o)
{
    if (c->own) {
        free(o);
        return -1;
    }
    o->next = c->list;
    c->list = o;
    return 0;
}

int q27(struct ctx *c)
{
    struct obj *o = mk("a");
    if (!o)
        return -1;
    if (give(c, o) < 0)
        return -1;
    o->flags = 1;
    return 0;
}

int q28(struct ctx *c)
{
    struct obj *o = mk("a");
    int r;
    if (!o)
        return -1;
    r = give(c, o);
    if (r == 0)
        o->flags = 1;
    return r;
}

char *q29(char *s)
{
    size_t n = strlen(s);
    char *t = realloc(s, n * 2);
    if (t == NULL) {
        free(s);
        return NULL;
    }
    t[n] = 0;
    return t;
}

int q30(struct ctx *c, const char *s)
{
    char *dup = NULL;
    const char *use = s;
    if (c->own)
        use = dup = strdup(s);
    if (!use)
        return -1;
    puts(use);
    free(dup);
    return s[0];
}

/* Frees what the object holds, not the object. */
int recompile(regex_t *r, const char *a, const char *b)
{
    if (regcomp(r, a, 0) != 0)
        return -1;
    regfree(r);
    if (regcomp(r, b, 0) != 0)
        return -1;
    regfree(r);
    free(r);
    return 0;
}
