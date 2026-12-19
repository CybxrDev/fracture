/* Objects that nobody else can see yet, or any more. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

struct conn {
    pthread_mutex_t mu;
    atomic_int refs;
    long total;
    int open;
    int hits;
    char *buf;
    struct conn *next;
};

static pthread_mutex_t list_mu = PTHREAD_MUTEX_INITIALIZER;
static struct conn *list;

static void *xalloc(size_t n)
{
    void *p = calloc(1, n);
    if (p == NULL)
        abort();
    return p;
}

static void conn_defaults(struct conn *c)
{
    c->open = 0;
    c->total = 0;
    c->hits = 0;
}

static void conn_publish(struct conn *c)
{
    pthread_mutex_lock(&list_mu);
    c->next = list;
    list = c;
    pthread_mutex_unlock(&list_mu);
}

struct conn *conn_new(void)
{
    struct conn *c = xalloc(sizeof *c);
    pthread_mutex_init(&c->mu, NULL);
    conn_defaults(c);
    c->open = 1;
    c->total = 5;
    return c;
}

struct conn *conn_create(int open)
{
    struct conn *c = conn_new();
    c->open = open;
    conn_publish(c);
    return c;
}

/* Finished only after others could find it. */
struct conn *conn_create_late(void)
{
    struct conn *c = conn_new();
    conn_publish(c);
    c->total = 1; // EXPECT: shared-state
    return c;
}

/* An object embedded in another, set up in place. */
void conn_init(struct conn *c)
{
    memset(c, 0, sizeof *c);
    pthread_mutex_init(&c->mu, NULL);
    c->open = 1;
    c->total = 0;
}

void conn_add(struct conn *c, long n)
{
    atomic_fetch_add(&c->refs, 1);
    pthread_mutex_lock(&c->mu);
    if (c->open) {
        c->total += n;
        c->hits++;
    }
    pthread_mutex_unlock(&c->mu);
}

void conn_stop(struct conn *c)
{
    pthread_mutex_lock(&c->mu);
    c->open = 0;
    c->total = -1;
    c->hits = 0;
    pthread_mutex_unlock(&c->mu);
}

long conn_sum(struct conn *c)
{
    long n;
    pthread_mutex_lock(&c->mu);
    n = c->total + c->hits + c->open;
    pthread_mutex_unlock(&c->mu);
    return n;
}

static void conn_wipe(struct conn *c)
{
    c->open = 0;
    c->total = 0;
}

void conn_free(struct conn *c)
{
    if (c == NULL)
        return;
    conn_wipe(c);
    c->total = 0;
    free(c->buf);
    pthread_mutex_destroy(&c->mu);
    free(c);
}

/* The last reference: free is certain once inside. */
void conn_unref(struct conn *c)
{
    if (atomic_fetch_sub(&c->refs, 1) != 1)
        return;
    c->open = 0;
    conn_free(c);
}

/* Here others may still hold a reference when `hits` changes. */
void conn_drop(struct conn *c)
{
    c->hits--; // EXPECT: shared-state
    if (atomic_fetch_sub(&c->refs, 1) == 1)
        conn_free(c);
}

/* A private copy on the stack. */
long conn_estimate(void)
{
    struct conn c;
    conn_init(&c);
    c.total = 9;
    c.open++;
    return c.total;
}

int conn_refs(struct conn *c) { return c->refs; }
