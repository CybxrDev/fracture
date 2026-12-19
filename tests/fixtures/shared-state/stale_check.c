/* A test made without the lock, acted on with it. */
#include <pthread.h>
#include <stdlib.h>

struct cache {
    pthread_mutex_t *lock;
    int count;
    int ready;
    int max;
};

void cache_add(struct cache *c)
{
    pthread_mutex_lock(c->lock);
    if (c->count < c->max)
        c->count++;
    pthread_mutex_unlock(c->lock);
}

void cache_del(struct cache *c)
{
    pthread_mutex_lock(c->lock);
    if (c->count > 0)
        c->count--;
    pthread_mutex_unlock(c->lock);
}

void cache_clear(struct cache *c)
{
    pthread_mutex_lock(c->lock);
    c->count = 0;
    c->ready = 0;
    pthread_mutex_unlock(c->lock);
}

void cache_add_racy(struct cache *c)
{
    if (c->count >= c->max) // EXPECT: shared-state
        return;
    pthread_mutex_lock(c->lock);
    c->count++;
    pthread_mutex_unlock(c->lock);
}

/* The copy is what gets stored back. */
void cache_double(struct cache *c)
{
    int n = c->count; // EXPECT: shared-state
    pthread_mutex_lock(c->lock);
    c->count = n * 2;
    pthread_mutex_unlock(c->lock);
}
