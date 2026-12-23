/* A lock built from atomics, next to an ordinary one in the same object. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>

struct gate { atomic_int busy; int spins; };
struct zone { pthread_mutex_t mu; struct gate gate; int kind; int *db; int serial; };

void gate_init(struct gate *g) { atomic_init(&g->busy, 0); }

void gate_lock(struct gate *g)
{
    while (atomic_exchange(&g->busy, 1))
        ;
}

void gate_unlock(struct gate *g) { atomic_store(&g->busy, 0); }

void zone_load(struct zone *z, int *db)
{
    pthread_mutex_lock(&z->mu);
    z->kind = 1;
    gate_lock(&z->gate);
    z->db = db;
    z->serial = 1;
    gate_unlock(&z->gate);
    pthread_mutex_unlock(&z->mu);
}

void zone_drop(struct zone *z)
{
    pthread_mutex_lock(&z->mu);
    z->kind = 0;
    gate_lock(&z->gate);
    z->db = NULL;
    z->serial = 0;
    gate_unlock(&z->gate);
    pthread_mutex_unlock(&z->mu);
}

void zone_bump(struct zone *z)
{
    pthread_mutex_lock(&z->mu);
    z->kind++;
    gate_lock(&z->gate);
    z->db = NULL;
    z->serial++;
    gate_unlock(&z->gate);
    pthread_mutex_unlock(&z->mu);
}

/* Holds the lock that matters, though not the one most others hold too. */
void zone_set_db(struct zone *z, int *db)
{
    gate_lock(&z->gate);
    z->db = db;
    gate_unlock(&z->gate);
}

void zone_clear_db(struct zone *z)
{
    gate_lock(&z->gate);
    z->db = NULL;
    gate_unlock(&z->gate);
}

void zone_renumber(struct zone *z)
{
    z->serial = 7; // EXPECT: shared-state
}

/* Neither lock. */
void zone_forget_db(struct zone *z)
{
    z->kind = 9; // EXPECT: shared-state
}
