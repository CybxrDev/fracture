/* Links belong to the list an object is in, and so does their lock. */
#include <pthread.h>
#include <stddef.h>

struct event { struct event *next; int kind; };
struct timer { struct timer *next; int due; };

struct queue { pthread_mutex_t mu; struct event *head; };
struct log { pthread_mutex_t mu; struct event *first; };
struct wheel { pthread_mutex_t mu; struct timer *slots; };

void queue_put(struct queue *q, struct event *e)
{
    pthread_mutex_lock(&q->mu);
    e->next = q->head;
    q->head = e;
    pthread_mutex_unlock(&q->mu);
}

struct event *queue_get(struct queue *q)
{
    struct event *e;
    pthread_mutex_lock(&q->mu);
    e = q->head;
    if (e) {
        q->head = e->next;
        e->next = NULL;
    }
    pthread_mutex_unlock(&q->mu);
    return e;
}

void queue_swap(struct queue *q, struct event *e)
{
    pthread_mutex_lock(&q->mu);
    e->next = q->head->next;
    q->head = e;
    pthread_mutex_unlock(&q->mu);
}

void log_put(struct log *l, struct event *e)
{
    pthread_mutex_lock(&l->mu);
    e->next = l->first;
    l->first = e;
    pthread_mutex_unlock(&l->mu);
}

/* In no list at all: the caller owns it. */
void event_chain(struct event *a, struct event *b)
{
    a->next = b;
}

/* All timers are in lists with the same lock. */
void wheel_put(struct wheel *w, struct timer *t)
{
    pthread_mutex_lock(&w->mu);
    t->next = w->slots;
    w->slots = t;
    pthread_mutex_unlock(&w->mu);
}

struct timer *wheel_get(struct wheel *w)
{
    struct timer *t;
    pthread_mutex_lock(&w->mu);
    t = w->slots;
    if (t) {
        w->slots = t->next;
        t->next = NULL;
    }
    pthread_mutex_unlock(&w->mu);
    return t;
}

void wheel_cut(struct wheel *w, struct timer *t)
{
    pthread_mutex_lock(&w->mu);
    w->slots = t;
    pthread_mutex_unlock(&w->mu);
    t->next = NULL; // EXPECT: shared-state
}
