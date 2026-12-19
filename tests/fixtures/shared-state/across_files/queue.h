#include <pthread.h>
struct lock { pthread_mutex_t m; };
struct link { struct link *next; };
struct queue {
    struct lock *lock;
    struct link items;
    int len;
};
struct job {
    struct queue *q;
    int state;
};
void lock_take(struct lock *l);
void lock_drop(struct lock *l);
void queue_push(struct queue *q, struct link *n);
struct link *queue_pop(struct queue *q);
struct job *job_get_locked(struct job *table, int i);
