/* A field with a lock of its own object, often used under another as well. */
#include <pthread.h>

struct resolver { pthread_mutex_t mu; int spill; int hits; };
struct bucket { pthread_mutex_t mu; struct resolver *res; int used; };

void bucket_join(struct bucket *b)
{
    pthread_mutex_lock(&b->mu);
    if (b->used > b->res->spill)
        b->used--;
    b->res->hits++;
    pthread_mutex_unlock(&b->mu);
}

void bucket_send(struct bucket *b)
{
    pthread_mutex_lock(&b->mu);
    pthread_mutex_lock(&b->res->mu);
    b->res->spill += 5;
    pthread_mutex_unlock(&b->res->mu);
    b->res->hits++;
    pthread_mutex_unlock(&b->mu);
}

void bucket_check(struct bucket *b)
{
    pthread_mutex_lock(&b->mu);
    if (b->used > b->res->spill)
        b->used = 0;
    if (b->res->hits > 9)
        b->res->hits = 0;
    pthread_mutex_unlock(&b->mu);
}

/* Holds the right lock, though not the one held most often. */
void resolver_tune(struct resolver *r, int n)
{
    pthread_mutex_lock(&r->mu);
    r->spill = n;
    pthread_mutex_unlock(&r->mu);
}

void resolver_clear(struct resolver *r)
{
    r->hits = 0; // EXPECT: shared-state
}
