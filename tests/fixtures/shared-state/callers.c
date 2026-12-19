/* Helpers called with the lock held, and helpers that give it up. */
#include <pthread.h>
#include <stddef.h>

struct pool {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int used;
    int waiting;
    int peak;
};

/* Every caller holds the lock. */
static void pool_grow(struct pool *p)
{
    p->used++;
    if (p->used > p->peak)
        p->peak = p->used;
}

static void pool_grow_twice(struct pool *p)
{
    pool_grow(p);
    pool_grow(p);
}

void pool_get(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    pool_grow(p);
    pthread_mutex_unlock(&p->mu);
}

void pool_get_two(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    pool_grow_twice(p);
    p->used += 0;
    pthread_mutex_unlock(&p->mu);
}

void pool_put(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->used--;
    pthread_mutex_unlock(&p->mu);
}

/* One caller of this forgets. */
static void pool_note(struct pool *p)
{
    p->waiting++; // EXPECT: shared-state
}

void pool_enter(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    pool_note(p);
    pthread_mutex_unlock(&p->mu);
}

void pool_enter_again(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->used++;
    pool_note(p);
    pthread_mutex_unlock(&p->mu);
}

void pool_leave(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->waiting--;
    pthread_mutex_unlock(&p->mu);
}

void pool_enter_wrong(struct pool *p)
{
    pool_note(p);
}

/* Gives the lock up while it does something slow; the caller has it again
 * afterwards. */
static void pool_slow(struct pool *p)
{
    pthread_mutex_unlock(&p->mu);
    p->used = 0; // EXPECT: shared-state
    pthread_mutex_lock(&p->mu);
}

void pool_work(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->used++;
    pool_slow(p);
    p->used--;
    pthread_mutex_unlock(&p->mu);
}

/* Gives it up for good. */
static void pool_done(struct pool *p)
{
    p->used--;
    pthread_mutex_unlock(&p->mu);
}

void pool_finish(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->used++;
    pool_done(p);
    p->used = 1; // EXPECT: shared-state
}

void pool_wait(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    while (p->used > 3)
        pthread_cond_wait(&p->cv, &p->mu);
    p->used++;
    pthread_mutex_unlock(&p->mu);
}
