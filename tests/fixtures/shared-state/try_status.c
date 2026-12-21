/* The result of trying a lock, turned into the program's own status. */
#include <pthread.h>

enum { OK = 0, BUSY = 17 };
#define TRY(m) (pthread_mutex_trylock(m) == 0 ? OK : BUSY)

struct zone { pthread_mutex_t mu; int serial; int dirty; };

void zone_bump(struct zone *z)
{
    pthread_mutex_lock(&z->mu);
    z->serial++;
    z->dirty = 1;
    pthread_mutex_unlock(&z->mu);
}

void zone_reset(struct zone *z)
{
    pthread_mutex_lock(&z->mu);
    z->serial = 0;
    z->dirty = 0;
    pthread_mutex_unlock(&z->mu);
}

int zone_get(struct zone *z)
{
    int n;
    pthread_mutex_lock(&z->mu);
    n = z->serial + z->dirty;
    pthread_mutex_unlock(&z->mu);
    return n;
}

int zone_try(struct zone *z)
{
    int result = TRY(&z->mu);
    if (result == OK) {
        z->serial++;
        pthread_mutex_unlock(&z->mu);
    }
    return result;
}

int zone_try_first(struct zone *z)
{
    int result;
    do {
        result = TRY(&z->mu);
    } while (result != OK);
    z->serial++;
    pthread_mutex_unlock(&z->mu);
    return result;
}

/* The wrong way round. */
int zone_try_wrong(struct zone *z)
{
    int result = TRY(&z->mu);
    if (result != OK) {
        z->serial++; // EXPECT: shared-state
        return result;
    }
    pthread_mutex_unlock(&z->mu);
    return result;
}
