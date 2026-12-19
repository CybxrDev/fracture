#include "queue.h"
#include <stdlib.h>

void lock_take(struct lock *l)
{
    if (pthread_mutex_lock(&l->m) != 0)
        abort();
}
void lock_drop(struct lock *l) { pthread_mutex_unlock(&l->m); }

static void link_add(struct link *head, struct link *n)
{
    n->next = head->next;
    head->next = n;
}

void queue_push(struct queue *q, struct link *n)
{
    lock_take(q->lock);
    link_add(&q->items, n);
    q->len++;
    lock_drop(q->lock);
}

struct link *queue_pop(struct queue *q)
{
    struct link *n;
    lock_take(q->lock);
    n = q->items.next;
    if (n) {
        q->items.next = n->next;
        q->len--;
    }
    lock_drop(q->lock);
    return n;
}

void queue_push_two(struct queue *q, struct link *a, struct link *b)
{
    lock_take(q->lock);
    link_add(&q->items, a);
    link_add(&q->items, b);
    q->len += 2;
    lock_drop(q->lock);
}
