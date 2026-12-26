/* A callee frees only when told to, and the caller passes the constant that
 * says no. */
#include <stdlib.h>
#include <string.h>

typedef void (*drop_fn)(void *);
void last_label(const char *label);
void count_one(void);

/* The log is so large that few ways through a function can be kept apart. */
#define EIGHT(DO, x) DO(x##0) DO(x##1) DO(x##2) DO(x##3) DO(x##4) DO(x##5) DO(x##6) DO(x##7)
#define ALL(DO)                                                                                \
    EIGHT(DO, a) EIGHT(DO, b) EIGHT(DO, c) EIGHT(DO, d) EIGHT(DO, e) EIGHT(DO, f)              \
    EIGHT(DO, g) EIGHT(DO, h) EIGHT(DO, i) EIGHT(DO, j) EIGHT(DO, k)
#define MEMBER(x) char *x;
#define CLEAR(x) free(notes.x); notes.x = NULL;
struct { ALL(MEMBER) } notes;

static void note(const char *what)
{
    ALL(CLEAR)
    notes.a0 = strdup(what);
}

struct node {
    struct node *next;
    struct node *prev;
    void *item;
};

struct chain {
    struct node head;
    struct node *spare;
    int spares;
    int count;
    drop_fn drop;
};

struct text {
    char *bytes;
    int len;
};

struct timer {
    int id;
    char *label;
};

/* so many ways to drop an item that the ways to end are merged */
static void drop_text(void *p)
{
    struct text *t = p;
    free(t->bytes);
    free(t);
}

static void drop_timer(void *p)
{
    struct timer *t = p;
    free(t->label);
    free(t);
}

void chain_init(struct chain *c, int kind)
{
    memset(c, 0, sizeof(*c));
    c->drop = kind == 0 ? free : kind == 1 ? drop_text : drop_timer;
}

static void recycle(struct chain *c, struct node *n)
{
    if (c->spares < 8) {
        n->next = c->spare;
        c->spare = n;
        c->spares++;
    } else {
        free(n);
    }
}

static void *chain_remove(struct chain *c, struct node *n, int drop_item)
{
    void *item;
    if (c == NULL || n == NULL || n == &c->head)
        return NULL;
    item = n->item;
    n->prev->next = n->next;
    n->next->prev = n->prev;
    recycle(c, n);
    c->count--;
    if (drop_item && c->drop) {
        c->drop(item);
        item = NULL;
    }
    return item;
}

int timer_cancel(struct chain *c, struct node *n)
{
    struct timer *t = n->item;
    int id;
    chain_remove(c, n, 0);
    id = t->id;
    drop_timer(t);
    return id;
}

int timer_cancel_badly(struct chain *c, struct node *n)
{
    struct timer *t = n->item;
    int id;
    chain_remove(c, n, 1);
    id = t->id; // EXPECT: lifetime
    return id;
}

/* the same through one more call, which passes the flag on */
static void chain_pop(struct chain *c, int drop_item)
{
    chain_remove(c, c->head.next, drop_item);
}

int timer_first(struct chain *c)
{
    struct timer *t = c->head.next->item;
    chain_pop(c, 0);
    return t->id;
}

int timer_first_badly(struct chain *c)
{
    struct timer *t = c->head.next->item;
    chain_pop(c, 1);
    return t->id; // EXPECT: lifetime
}

/* what is kept is shrunk, and a copy is made first if the caller keeps it */
struct store {
    char **parts;
    int n;
    int room;
};

static int store_add(struct store *s, char *part, size_t len, size_t used, int copy)
{
    if (len == 0)
        return -1;
    note("add");
    if (copy) {
        char *own = malloc(len);
        if (own == NULL)
            return -1;
        memcpy(own, part, len);
        part = own;
    }
    if (s->n > 0 && s->parts[s->n - 1] == NULL) {
        note("hole");
        return -1;
    }
    if (!copy && used < len)
        part = realloc(part, used);
    if (s->n == s->room) {
        s->room += 16;
        s->parts = realloc(s->parts, s->room * sizeof(char *));
    }
    s->parts[s->n++] = part;
    return s->n;
}

int store_twice(struct store *s, size_t len)
{
    char *part = calloc(1, len);
    if (part == NULL)
        return -1;
    store_add(s, part, len, 32, 1);
    store_add(s, part, len, 32, 1);
    free(part);
    return 0;
}

int store_badly(struct store *s, size_t len)
{
    char *part = calloc(1, len);
    if (part == NULL)
        return -1;
    store_add(s, part, len, 32, 0);
    free(part); // EXPECT: lifetime
    return 0;
}

/* followed only if told to */
static void finish(struct timer *t, int report)
{
    if (report)
        last_label(t->label); // EXPECT: lifetime
    count_one();
}

void quiet_end(struct timer *t)
{
    free(t);
    finish(t, 0);
}

void loud_end(struct timer *t)
{
    free(t);
    finish(t, 1);
}
