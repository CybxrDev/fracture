/* Nobody can hold a lock that is not initialised yet, even if the object can
 * already be found. */
#include <pthread.h>
#include <stdlib.h>

struct pool { pthread_mutex_t mu; int busy; int done; };
static struct pool *current;

void pool_start(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->busy = 1;
    p->done = 0;
    pthread_mutex_unlock(&p->mu);
}

void pool_stop(struct pool *p)
{
    pthread_mutex_lock(&p->mu);
    p->busy = 0;
    p->done = 1;
    pthread_mutex_unlock(&p->mu);
}

int pool_both(struct pool *p)
{
    int r;
    pthread_mutex_lock(&p->mu);
    r = p->busy + p->done;
    pthread_mutex_unlock(&p->mu);
    return r;
}

int pool_new(void)
{
    struct pool *p = malloc(sizeof *p);
    if (p == NULL)
        return -1;
    current = p;
    p->busy = 0;
    if (pthread_mutex_init(&p->mu, NULL) != 0)
        return -1;
    p->done = 0; // EXPECT: shared-state
    return 0;
}
