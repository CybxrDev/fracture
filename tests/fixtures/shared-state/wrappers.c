/* Several ways in, one omission. */
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>

struct req { pthread_mutex_t mu; int flags; int tries; };
struct msg { int type; int from; };
struct post { pthread_mutex_t mu; int sent; };

static void req_mark(struct req *r)
{
    r->flags |= 1; // EXPECT: shared-state
}

void req_retry(struct req *r)
{
    pthread_mutex_lock(&r->mu);
    req_mark(r);
    r->tries++;
    pthread_mutex_unlock(&r->mu);
}

void req_stop(struct req *r)
{
    pthread_mutex_lock(&r->mu);
    r->flags = 0;
    pthread_mutex_unlock(&r->mu);
}

int req_marked(struct req *r)
{
    int n;
    pthread_mutex_lock(&r->mu);
    n = r->flags;
    pthread_mutex_unlock(&r->mu);
    return n;
}

void req_wait(struct req *r)
{
    pthread_mutex_lock(&r->mu);
    while (r->flags)
        r->tries++;
    pthread_mutex_unlock(&r->mu);
}

void req_start_with(struct req *r, int how)
{
    if (how)
        req_mark(r);
}

void req_start(struct req *r) { req_start_with(r, 1); }
void req_start_quietly(struct req *r) { req_start_with(r, 2); }
void req_start_late(struct req *r) { req_start_with(r, 3); }

/* A constructor for messages of any size. */
void *get(void *pool, size_t n);

struct msg *msg_new(void *pool, int type, size_t size)
{
    struct msg *m = get(pool, size);
    if (m == NULL)
        return NULL;
    m->type = type;
    m->from = 0;
    return m;
}

int post_send(struct post *p, void *pool)
{
    struct msg *m;
    pthread_mutex_lock(&p->mu);
    m = msg_new(pool, 1, sizeof(*m));
    p->sent++;
    pthread_mutex_unlock(&p->mu);
    return m != NULL;
}

int post_send_two(struct post *p, void *pool)
{
    struct msg *m;
    pthread_mutex_lock(&p->mu);
    m = msg_new(pool, 2, sizeof(*m));
    if (m)
        m->type = 3;
    p->sent += 2;
    pthread_mutex_unlock(&p->mu);
    return m != NULL;
}

int post_send_other(struct post *p, void *pool)
{
    struct msg *m;
    pthread_mutex_lock(&p->mu);
    m = msg_new(pool, 4, sizeof(*m));
    if (m)
        m->type = 5;
    p->sent += 3;
    pthread_mutex_unlock(&p->mu);
    return m != NULL;
}

struct msg *msg_alone(void *pool)
{
    return msg_new(pool, 9, sizeof(struct msg));
}
