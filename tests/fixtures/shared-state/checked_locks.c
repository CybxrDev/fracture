/* Locks taken through macros that turn the result into another value and test that,
 * as portable code does. */
#include <pthread.h>
#include <stdlib.h>

enum { OK = 0, FAILED = 34 };

void check_failed(const char *file, int line)
{
    (void)file;
    (void)line;
    abort();
}

#define CHECK(c) ((void)((c) || (check_failed(__FILE__, __LINE__), 0)))
#define LOCK(l) CHECK((pthread_mutex_lock(l) == 0 ? OK : FAILED) == OK)
#define UNLOCK(l) CHECK((pthread_mutex_unlock(l) == 0 ? OK : FAILED) == OK)

struct queue {
    pthread_mutex_t lock;
    int length;
};

void push(struct queue *q)
{
    LOCK(&q->lock);
    q->length++;
    UNLOCK(&q->lock);
}

void pop(struct queue *q)
{
    LOCK(&q->lock);
    q->length--;
    UNLOCK(&q->lock);
}

int drain(struct queue *q)
{
    int n;
    LOCK(&q->lock);
    n = q->length;
    q->length = 0;
    UNLOCK(&q->lock);
    return n;
}

void restart(struct queue *q)
{
    q->length = 0; // EXPECT: shared-state
    LOCK(&q->lock);
    q->length++;
    UNLOCK(&q->lock);
}
