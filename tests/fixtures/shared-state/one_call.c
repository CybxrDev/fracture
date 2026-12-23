/* One call without the lock, and two helpers that needed it. */
#include <pthread.h>

struct zone { pthread_mutex_t mu; int kind; int raw; };

static int zone_kind(struct zone *z) { return z->kind == 1; } // EXPECT: shared-state
static int zone_raw(struct zone *z) { return z->raw == 1; }

static int zone_name(struct zone *z) { return zone_kind(z) + 2 * zone_raw(z); }

int zone_a(struct zone *z)
{
    int r;
    pthread_mutex_lock(&z->mu);
    z->kind = 1;
    z->raw = 0;
    r = zone_name(z);
    pthread_mutex_unlock(&z->mu);
    return r;
}

int zone_b(struct zone *z)
{
    int r;
    pthread_mutex_lock(&z->mu);
    z->kind = 0;
    z->raw = 1;
    r = zone_name(z);
    pthread_mutex_unlock(&z->mu);
    return r;
}

int zone_c(struct zone *z)
{
    int r;
    pthread_mutex_lock(&z->mu);
    z->kind = 2;
    z->raw = 2;
    r = zone_name(z);
    pthread_mutex_unlock(&z->mu);
    return r;
}

int zone_log(struct zone *z)
{
    return zone_name(z);
}
