/* Buckets inside the object they point back to: the lock of a bucket is within
 * reach of the object, but the object has its own. Also locks as data. */
#include <pthread.h>

struct owner;
struct slot { pthread_mutex_t mu; struct owner *up; int used; };
struct gate { pthread_mutex_t mu; int readers; };
struct owner { pthread_mutex_t mu; struct slot *slots; struct gate gate; int spill; int hits; };

static void gate_enter(struct gate *g)
{
    pthread_mutex_lock(&g->mu);
    g->readers++;
}

static void gate_leave(struct gate *g)
{
    g->readers--;
    pthread_mutex_unlock(&g->mu);
}

void slot_join(struct owner *o, int i)
{
    pthread_mutex_lock(&o->slots[i].mu);
    if (o->slots[i].used > o->spill)
        o->hits++;
    gate_enter(&o->gate);
    gate_leave(&o->gate);
    pthread_mutex_unlock(&o->slots[i].mu);
}

void slot_grow(struct owner *o, int i)
{
    pthread_mutex_lock(&o->slots[i].mu);
    pthread_mutex_lock(&o->mu);
    o->spill += 5;
    pthread_mutex_unlock(&o->mu);
    o->hits++;
    gate_enter(&o->gate);
    gate_leave(&o->gate);
    pthread_mutex_unlock(&o->slots[i].mu);
}

void slot_check(struct owner *o, int i)
{
    pthread_mutex_lock(&o->slots[i].mu);
    if (o->slots[i].used > o->spill)
        o->hits = 0;
    gate_enter(&o->gate);
    gate_leave(&o->gate);
    pthread_mutex_unlock(&o->slots[i].mu);
}

void owner_tune(struct owner *o, int n)
{
    pthread_mutex_lock(&o->mu);
    o->spill = n;
    pthread_mutex_unlock(&o->mu);
}

void owner_pass(struct owner *o)
{
    gate_enter(&o->gate);
    gate_leave(&o->gate);
}

void owner_clear(struct owner *o)
{
    o->hits = 0; // EXPECT: shared-state
}
