/* Correct handling of tables, lists and copies. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct ent {
    char *name;
    char *val;
    struct ent *next;
    int type;
};

struct tab {
    struct ent **v;
    int n, cap;
    struct ent *hash[31];
    struct ent inl[4];
    char *cur;
    int state;
};
static struct tab T;
static char *path;
static struct ent *cache;

void ent_free(struct ent *e)
{
    if (e) {
        free(e->name);
        free(e->val);
        free(e);
    }
}

void del(struct tab *t, int i)
{
    ent_free(t->v[i]);
    t->v[i] = t->v[--t->n];
}

void del2(struct tab *t, int i)
{
    struct ent *e = t->v[i];
    memmove(&t->v[i], &t->v[i + 1], (t->n - i - 1) * sizeof *t->v);
    t->n--;
    ent_free(e);
}

void hash_clear(struct tab *t)
{
    int i;
    struct ent *e, *n;
    for (i = 0; i < 31; i++) {
        for (e = t->hash[i]; e; e = n) {
            n = e->next;
            ent_free(e);
        }
        t->hash[i] = NULL;
    }
}

int hash_del(struct tab *t, const char *k)
{
    struct ent **pp, *e;
    for (pp = &t->hash[k[0] % 31]; (e = *pp) != NULL; pp = &e->next)
        if (!strcmp(e->name, k)) {
            *pp = e->next;
            ent_free(e);
            return 0;
        }
    return -1;
}

int cfg(struct ent *e, const char *k, const char *v)
{
    switch (k[0]) {
    case 'n':
        free(e->name);
        e->name = strdup(v);
        break;
    case 'v':
        free(e->val);
        e->val = strdup(v);
        break;
    default:
        return -1;
    }
    return e->name != NULL;
}

int two(struct ent *e)
{
    if (cfg(e, "n", "a") < 0)
        return -1;
    if (cfg(e, "n", "b") < 0)
        return -1;
    return e->name ? e->name[0] : 0;
}

int replace(char **dst, const char *s)
{
    char *n = strdup(s);
    if (!n)
        return -1;
    free(*dst);
    *dst = n;
    return 0;
}

int use_replace(struct tab *t)
{
    if (replace(&t->cur, "a"))
        return -1;
    if (replace(&t->cur, "b"))
        return -1;
    return t->cur[0];
}

void maybe(char *p, int own)
{
    if (own)
        free(p);
}

int flag0(char *p)
{
    maybe(p, 0);
    return p[0];
}

enum { DO_FREE = 1 };

void opt(char *p, int fl)
{
    puts(p);
    if (fl & DO_FREE)
        free(p);
}

int phases(const char *in)
{
    char *a = NULL, *b = NULL, *c = NULL;
    int rc = -1;
    a = strdup(in);
    if (!a)
        goto done;
    b = strdup(a);
    if (!b)
        goto done;
    if (b[0] == 'x') {
        free(b);
        b = NULL;
    }
    c = strdup(a);
    if (!c)
        goto done;
    if (b)
        c[0] = b[0];
    rc = 0;
done:
    free(c);
    free(b);
    if (rc) {
        free(a);
        a = NULL;
    }
    if (a) {
        rc = a[0];
        free(a);
    }
    return rc;
}

void set_path(const char *p)
{
    if (path) {
        free(path);
        path = NULL;
    }
    if (p)
        path = strdup(p);
}

struct ent *lookup(const char *k)
{
    struct ent *e;
    for (e = cache; e; e = e->next)
        if (!strcmp(e->name, k))
            return e;
    return NULL;
}

void evict(const char *k)
{
    struct ent *e = lookup(k);
    struct ent **pp;
    if (!e)
        return;
    for (pp = &cache; *pp != e; pp = &(*pp)->next)
        ;
    *pp = e->next;
    ent_free(e);
}

int evict_twice(void)
{
    evict("a");
    evict("b");
    return cache ? cache->type : 0;
}

void unlink_ent(struct ent *e)
{
    struct ent *p;
    if (cache == e) {
        cache = e->next;
        return;
    }
    for (p = cache; p; p = p->next)
        if (p->next == e) {
            p->next = e->next;
            return;
        }
}

void evict3(const char *k)
{
    struct ent *e = lookup(k);
    if (e) {
        unlink_ent(e);
        ent_free(e);
    }
    if (cache)
        cache->type = 1;
}

int loop_reuse(FILE *f)
{
    char *buf = NULL;
    int i, n = 0;
    for (i = 0; i < 9; i++) {
        if (!buf) {
            buf = malloc(9);
            if (!buf)
                return -1;
        }
        if (!fgets(buf, 9, f)) {
            free(buf);
            buf = NULL;
            continue;
        }
        n += buf[0];
    }
    free(buf);
    return n;
}

struct ent *dup_ent(const struct ent *s)
{
    struct ent *d = malloc(sizeof *d);
    if (!d)
        return NULL;
    *d = *s;
    d->name = strdup(s->name);
    d->val = s->val ? strdup(s->val) : NULL;
    if (!d->name) {
        ent_free(d);
        return NULL;
    }
    return d;
}

int dd(struct ent *s)
{
    struct ent *d = dup_ent(s);
    if (!d)
        return s->type;
    ent_free(d);
    return s->name[0];
}

struct ent *grow_node(struct ent *e)
{
    struct ent *n = realloc(e, 2 * sizeof *e);
    if (!n) {
        ent_free(e);
        return NULL;
    }
    return n;
}

int gn(struct ent *e)
{
    if (!(e = grow_node(e)))
        return -1;
    e->type = 2;
    return e->type;
}

int state(struct tab *t)
{
    if (t->state == 1) {
        free(t->cur);
        t->state = 0;
    }
    if (t->state == 1)
        return t->cur[0];
    return 0;
}

int msg(int bad)
{
    char *m = NULL;
    int r = 0;
    if (bad) {
        m = strdup("x");
        r = -1;
    }
    if (r < 0) {
        if (m)
            puts(m);
        free(m);
        return r;
    }
    return r;
}

int asgn(struct tab *t)
{
    char *s = t->cur;
    t->cur = NULL;
    free(s);
    t->cur = strdup("n");
    return t->cur ? t->cur[0] : 0;
}

void nested(struct tab *t)
{
    struct ent *e = t->hash[0];
    if (e && e->next) {
        struct ent *n = e->next;
        e->next = n->next;
        ent_free(n);
    }
    if (e)
        e->type = 0;
}

struct ent *pop(struct tab *t)
{
    struct ent *e = t->hash[1];
    if (e)
        t->hash[1] = e->next;
    return e;
}

void popall(struct tab *t)
{
    struct ent *e;
    while ((e = pop(t)))
        ent_free(e);
}

struct ent *popg(void)
{
    struct ent *e = cache;
    if (e)
        cache = e->next;
    return e;
}

void popallg(void)
{
    struct ent *e;
    while ((e = popg()) != NULL)
        ent_free(e);
}

void repl(struct ent *a)
{
    struct ent tmp = *a;
    a->name = strdup("q");
    free(tmp.name);
    if (a->name)
        puts(a->name);
}
