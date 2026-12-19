#include "noted.h"

struct stats stats = { PTHREAD_MUTEX_INITIALIZER, 0, 0 };

void stats_stored(size_t bytes)
{
    pthread_mutex_lock(&stats.lock);
    stats.stored++;
    stats.bytes += bytes;
    pthread_mutex_unlock(&stats.lock);
}

void stats_dropped(size_t bytes)
{
    pthread_mutex_lock(&stats.lock);
    stats.stored--;
    stats.bytes -= bytes;
    pthread_mutex_unlock(&stats.lock);
}

unsigned long stats_reset(void)
{
    unsigned long old;
    pthread_mutex_lock(&stats.lock);
    old = stats.stored;
    stats.stored = 0;
    stats.bytes = 0;
    pthread_mutex_unlock(&stats.lock);
    return old;
}
