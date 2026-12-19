/* Code that shares nothing by a rule, or too little to infer one. */
#include <pthread.h>
#include <semaphore.h>

struct ring {
    pthread_mutex_t mu;
    sem_t items;
    int head;
    int tail;
    int cold;
    int flags;
};

struct other {
    pthread_mutex_t mu;
    int flags;
};

static int seen_once;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_mutex_t gm = PTHREAD_MUTEX_INITIALIZER;
static int *config;
static int defaults[4];

/* Two accesses under the lock say nothing. */
void ring_cold(struct ring *r)
{
    pthread_mutex_lock(&r->mu);
    r->cold = 1;
    pthread_mutex_unlock(&r->mu);
}
void ring_warm(struct ring *r) { r->cold = 0; }

/* Half and half: no rule. */
void ring_a(struct ring *r) { r->flags = 1; }
void ring_b(struct ring *r) { r->flags = 2; }
void ring_c(struct ring *r) { r->flags = 3; }
void ring_d(struct ring *r)
{
    pthread_mutex_lock(&r->mu);
    r->flags = 4;
    r->head++;
    pthread_mutex_unlock(&r->mu);
}
void ring_e(struct ring *r)
{
    pthread_mutex_lock(&r->mu);
    r->flags = 5;
    r->head++;
    pthread_mutex_unlock(&r->mu);
}
void ring_f(struct ring *r)
{
    pthread_mutex_lock(&r->mu);
    r->flags = 6;
    r->tail++;
    pthread_mutex_unlock(&r->mu);
}

/* A field of the same name elsewhere. */
void other_set(struct other *o) { o->flags = 1; }

/* A semaphore that counts items is not a lock. */
void ring_push(struct ring *r)
{
    r->tail++;
    sem_post(&r->items);
}
void ring_pop(struct ring *r)
{
    sem_wait(&r->items);
    r->head++;
}

/* Runs once, before anybody gets past pthread_once. */
static void setup(void)
{
    config = defaults;
    seen_once = 1;
}

static void need(void) { pthread_once(&once, setup); }

int config_get(int i)
{
    int v;
    need();
    pthread_mutex_lock(&gm);
    v = config[i] + seen_once;
    pthread_mutex_unlock(&gm);
    return v;
}
void config_set(int *c)
{
    need();
    pthread_mutex_lock(&gm);
    config = c;
    seen_once++;
    pthread_mutex_unlock(&gm);
}
void config_swap(int *c)
{
    need();
    pthread_mutex_lock(&gm);
    config = c;
    seen_once++;
    pthread_mutex_unlock(&gm);
}

/* Atomic accesses need no lock, even if most happen to be under one. */
struct gauge {
    pthread_mutex_t mu;
    _Atomic int level;
    int marks;
    int plain[4];
};
void gauge_a(struct gauge *g)
{
    pthread_mutex_lock(&g->mu);
    g->level++;
    __atomic_add_fetch(&g->marks, 1, __ATOMIC_SEQ_CST);
    pthread_mutex_unlock(&g->mu);
}
void gauge_b(struct gauge *g)
{
    pthread_mutex_lock(&g->mu);
    g->level = 0;
    g->marks = 0;
    pthread_mutex_unlock(&g->mu);
}
void gauge_c(struct gauge *g)
{
    pthread_mutex_lock(&g->mu);
    g->level--;
    g->marks = 1;
    pthread_mutex_unlock(&g->mu);
}
void gauge_d(struct gauge *g)
{
    g->level = 9;
    __atomic_store_n(&g->marks, 9, __ATOMIC_SEQ_CST);
}
