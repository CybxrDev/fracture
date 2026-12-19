#include "queue.h"
#include <stddef.h>

/* The lock is in the parent object, reached through a pointer. */
void job_start(struct job *j)
{
    lock_take(j->q->lock);
    j->state = 1;
    lock_drop(j->q->lock);
}

void job_stop(struct job *j)
{
    struct queue *q = j->q;
    lock_take(q->lock);
    j->state = 2;
    lock_drop(q->lock);
}

/* Returns with the lock held, or NULL. */
struct job *job_get_locked(struct job *table, int i)
{
    struct job *j = &table[i];
    lock_take(j->q->lock);
    if (j->state == 0) {
        lock_drop(j->q->lock);
        return NULL;
    }
    return j;
}

int job_pause(struct job *table, int i)
{
    struct job *j = job_get_locked(table, i);
    if (j == NULL)
        return -1;
    j->state = 3;
    lock_drop(j->q->lock);
    return 0;
}

void job_cancel(struct job *j)
{
    j->state = 9; // EXPECT: shared-state
}

void queue_reset(struct queue *q)
{
    q->len = 0; // EXPECT: shared-state
}
