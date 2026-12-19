/* A program with threads that share an object of main's. */
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

struct pack {
    pthread_mutex_t mu;
    int sum;
    int fails;
    int refs;
    int width;
    char *note;
    int q[4];
};

struct part { struct pack *pack; int from; int to; };

static long tally(int n)
{
    static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
    static long calls;
    long r;
    pthread_mutex_lock(&mu);
    calls += n;
    r = calls;
    pthread_mutex_unlock(&mu);
    return r;
}

/* The failure of the lock itself is no use without the lock. */
static int pack_add(struct pack *p, int n)
{
    if (pthread_mutex_lock(&p->mu) != 0) {
        p->fails++;
        return -1;
    }
    p->sum += n;
    p->fails = 0;
    assert(p->width > 0);
    pthread_mutex_unlock(&p->mu);
    return 0;
}

static void pack_fail(struct pack *p)
{
    int e = pthread_mutex_lock(&p->mu);
    assert(e == 0);
    p->fails++;
    p->sum = 0;
    pthread_mutex_unlock(&p->mu);
}

static int pack_level(struct pack *p)
{
    int r;
    pthread_mutex_lock(&p->mu);
    r = p->fails > 3 ? p->sum : p->fails;
    pthread_mutex_unlock(&p->mu);
    return r;
}

static void *run_part(void *arg)
{
    struct part *w = arg;
    int i;
    for (i = w->from; i < w->to; i++)
        if (pack_add(w->pack, i) != 0)
            pack_fail(w->pack);
    if (w->from == 0)
        w->pack->sum++; // EXPECT: shared-state
    tally(1);
    return NULL;
}

/* Deeper: neither step takes the lock. */
static void clear_sum(struct pack *p)
{
    p->sum = 0; // EXPECT: shared-state
}
static void clear_all(struct pack *p) { clear_sum(p); }
void pack_reset(struct pack *p)
{
    pthread_mutex_lock(&p->mu);
    clear_all(p);
    pthread_mutex_unlock(&p->mu);
}
static void *timer(void *arg)
{
    clear_all(arg);
    return NULL;
}

/* References counted under the lock; the last one frees. */
struct pack *pack_get(struct pack *p)
{
    pthread_mutex_lock(&p->mu);
    p->refs++;
    pthread_mutex_unlock(&p->mu);
    return p;
}
struct pack *pack_peek(struct pack *p)
{
    pthread_mutex_lock(&p->mu);
    assert(p->refs > 0);
    pthread_mutex_unlock(&p->mu);
    return p;
}
void pack_put(struct pack *p)
{
    int left;
    pthread_mutex_lock(&p->mu);
    left = --p->refs;
    pthread_mutex_unlock(&p->mu);
    if (left == 0) {
        p->sum = 0;
        free(p->note);
        free(p);
    }
}
void pack_put_wrong(struct pack *p)
{
    if (--p->refs == 0) { // EXPECT: shared-state
        free(p->note);
        free(p);
    }
}

int main(void)
{
    struct pack pack = { .width = 3 };
    struct part part[2];
    pthread_t t[2], tm;
    int i;

    pthread_mutex_init(&pack.mu, NULL);
    pack.sum = 0;
    pack.fails = 0;
    for (i = 0; i < 2; i++) {
        part[i].pack = &pack;
        part[i].from = i * 10;
        part[i].to = i * 10 + 10;
        if (pthread_create(&t[i], NULL, run_part, &part[i]) != 0)
            return 1;
    }
    if (pthread_create(&tm, NULL, timer, &pack) != 0)
        return 1;
    for (i = 0; i < 2; i++)
        pthread_join(t[i], NULL);
    pthread_join(tm, NULL);
    printf("%d %d\n", pack.sum, pack_level(&pack));
    return 0;
}
