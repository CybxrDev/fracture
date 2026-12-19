/* Read and write locks. */
#include <pthread.h>

struct map {
    pthread_rwlock_t lock;
    int size;
    int *slots;
};

int map_size(struct map *m)
{
    int n;
    pthread_rwlock_rdlock(&m->lock);
    n = m->size;
    pthread_rwlock_unlock(&m->lock);
    return n;
}

int map_get(struct map *m, int i)
{
    int v = -1;
    pthread_rwlock_rdlock(&m->lock);
    if (i < m->size)
        v = m->slots[i];
    pthread_rwlock_unlock(&m->lock);
    return v;
}

void map_put(struct map *m, int i, int v)
{
    pthread_rwlock_wrlock(&m->lock);
    if (i >= m->size)
        m->size = i;
    m->slots[i] = v;
    pthread_rwlock_unlock(&m->lock);
}

void map_clear(struct map *m)
{
    pthread_rwlock_wrlock(&m->lock);
    m->size = 0;
    m->slots[0] = 0;
    pthread_rwlock_unlock(&m->lock);
}

/* Changes it with only the read lock. */
void map_trim(struct map *m)
{
    pthread_rwlock_rdlock(&m->lock);
    m->size--; // EXPECT: shared-state
    pthread_rwlock_unlock(&m->lock);
}

/* What the pointer leads to is protected as well. */
void map_poke(struct map *m, int v)
{
    m->slots[1] = v; // EXPECT: shared-state
}
