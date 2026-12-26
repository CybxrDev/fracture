/* An object made as a copy of another has its fields. */
#include <stdlib.h>
#include <string.h>

typedef void *(*dup_fn)(void *pool, const void *from, unsigned size);

static void *plain_new(void *pool, unsigned size)
{
    (void)pool;
    if (size == 0 || size > 1u << 20)
        return NULL;
    return malloc(size);
}

static void *plain_dup(void *pool, const void *from, unsigned size)
{
    void *new;
    if (size > 1u << 20)
        return NULL;
    new = plain_new(pool, size);
    if (new != NULL && from != NULL)
        memmove(new, from, size);
    return new;
}

struct memory {
    dup_fn dup;
};
static struct memory memory = { plain_dup };

/* one more call in between */
static void *copy_of(void *pool, const void *from, unsigned size)
{
    return memory.dup(pool, from, size);
}

struct curve {
    unsigned n;
    double *points;
};

void *curve_dup(void *pool, const void *from)
{
    struct curve *c = copy_of(pool, from, sizeof(struct curve));
    if (c == NULL)
        return NULL;
    c->points = copy_of(pool, c->points, c->n * sizeof(double));
    return c;
}

/* a copy of nothing */
struct curve3 {
    unsigned n;
    double *points;
};

void *curve3_new(void *pool, const double *points)
{
    struct curve3 *c = copy_of(pool, NULL, sizeof(struct curve3));
    if (c == NULL)
        return NULL;
    c->points = copy_of(pool, points, c->n * sizeof(double)); // EXPECT: object-state
    return c;
}

/* not a copy: one field depends on an argument that may be missing */
struct label {
    unsigned len;
    char *text;
};

static struct label *label_new(const char *text)
{
    struct label *l = malloc(sizeof(struct label));
    if (l == NULL)
        return NULL;
    l->text = NULL;
    if (text != NULL)
        l->len = strlen(text);
    return l;
}

unsigned label_size(const char *text)
{
    struct label *l = label_new(text);
    unsigned n;
    if (l == NULL)
        return 0;
    n = l->len; // EXPECT: object-state
    free(l);
    return n;
}
