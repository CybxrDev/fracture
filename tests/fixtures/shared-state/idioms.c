/* Usual ways to write correct code, and one slip in each. */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- One exit, with a flag that says whether to unlock. ---- */
struct dev {
    pthread_mutex_t mu;
    int fd;
    int err;
    unsigned busy : 1;
};

int dev_open(struct dev *d, int fd)
{
    int r = -1;
    pthread_mutex_lock(&d->mu);
    if (d->fd >= 0)
        goto out;
    d->fd = fd;
    d->err = 0;
    r = 0;
out:
    pthread_mutex_unlock(&d->mu);
    return r;
}

int dev_try(struct dev *d)
{
    int locked = pthread_mutex_trylock(&d->mu) == 0;
    int r = 0;
    if (locked) {
        r = d->fd;
        d->err = 0;
        d->busy = 1;
    }
    if (locked)
        pthread_mutex_unlock(&d->mu);
    return r;
}

/* The lock is given up while waiting, and taken again. */
void dev_drain(struct dev *d)
{
    pthread_mutex_lock(&d->mu);
    while (d->fd >= 0) {
        d->busy = 0;
        pthread_mutex_unlock(&d->mu);
        puts("waiting");
        pthread_mutex_lock(&d->mu);
        d->err++;
    }
    d->busy = 1;
    pthread_mutex_unlock(&d->mu);
}

void dev_drain_wrong(struct dev *d)
{
    pthread_mutex_lock(&d->mu);
    while (d->fd >= 0) {
        pthread_mutex_unlock(&d->mu);
        d->err++; // EXPECT: shared-state
        pthread_mutex_lock(&d->mu);
    }
    pthread_mutex_unlock(&d->mu);
}

void dev_fail(struct dev *d, int kind)
{
    pthread_mutex_lock(&d->mu);
    switch (kind) {
    case 1:
        d->err = 1;
        break;
    case 2:
        d->err = 2;
        pthread_mutex_unlock(&d->mu);
        return;
    default:
        d->fd = -1;
    }
    d->busy = 0;
    pthread_mutex_unlock(&d->mu);
}

/* The early case has unlocked already. */
int dev_fail_wrong(struct dev *d, int kind)
{
    pthread_mutex_lock(&d->mu);
    if (kind == 3)
        pthread_mutex_unlock(&d->mu);
    else
        d->err = kind;
    d->fd = -1; // EXPECT: shared-state
    if (kind != 3)
        pthread_mutex_unlock(&d->mu);
    return 0;
}

/* ---- A lock for each bucket. ---- */
struct bucket {
    pthread_mutex_t mu;
    struct item *head;
    int len;
    long pad[4];
};
struct table {
    struct bucket slot[16];
    struct bucket *more;
    int size;
};
struct item {
    struct item *next;
    int key;
    int seen;
};

void table_add(struct table *t, struct item *n)
{
    struct bucket *b = &t->slot[n->key % 16];
    pthread_mutex_lock(&b->mu);
    n->next = b->head;
    b->head = n;
    b->len++;
    pthread_mutex_unlock(&b->mu);
}

struct item *table_find(struct table *t, int key)
{
    struct item *n;
    int h = key % 16;
    pthread_mutex_lock(&t->slot[h].mu);
    for (n = t->slot[h].head; n; n = n->next)
        if (n->key == key) {
            n->seen++;
            break;
        }
    pthread_mutex_unlock(&t->slot[h].mu);
    return n;
}

int table_len(struct table *t)
{
    int i, n = 0;
    for (i = 0; i < 16; i++) {
        struct bucket *b = &t->slot[i];
        pthread_mutex_lock(&b->mu);
        n += b->len;
        pthread_mutex_unlock(&b->mu);
    }
    return n;
}

static void bucket_clear(struct bucket *b)
{
    pthread_mutex_lock(&b->mu);
    b->head = NULL;
    b->len = 0;
    pthread_mutex_unlock(&b->mu);
}

void table_clear(struct table *t)
{
    int i;
    for (i = 0; i < 16; i++)
        bucket_clear(&t->slot[i]);
}

void bucket_drop(struct bucket *b)
{
    pthread_mutex_lock(&b->mu);
    if (b->head)
        b->head = b->head->next;
    b->len--;
    pthread_mutex_unlock(&b->mu);
}

void bucket_drop_wrong(struct bucket *b)
{
    if (b->head == NULL) // EXPECT: shared-state
        return;
    pthread_mutex_lock(&b->mu);
    b->head = b->head->next;
    b->len--;
    pthread_mutex_unlock(&b->mu);
}

/* ---- Called through a table, always with the lock held. ---- */
struct plug;
struct plug_ops {
    void (*step)(struct plug *);
    void (*stop)(struct plug *);
};
struct plug {
    const struct plug_ops *ops;
    pthread_mutex_t mu;
    int phase;
    int runs;
    int spare[3];
};

static void a_step(struct plug *p) { p->phase = 1; p->runs++; }
static void b_step(struct plug *p) { p->phase = 2; p->runs++; }
static void a_stop(struct plug *p) { p->phase = 0; }
static void b_stop(struct plug *p) { p->phase = -1; }
const struct plug_ops a_ops = { a_step, a_stop };
const struct plug_ops b_ops = { b_step, b_stop };

void plug_step(struct plug *p)
{
    pthread_mutex_lock(&p->mu);
    p->ops->step(p);
    pthread_mutex_unlock(&p->mu);
}
void plug_stop(struct plug *p)
{
    pthread_mutex_lock(&p->mu);
    p->ops->stop(p);
    pthread_mutex_unlock(&p->mu);
}
int plug_phase(struct plug *p)
{
    int r;
    pthread_mutex_lock(&p->mu);
    r = p->phase + p->runs;
    pthread_mutex_unlock(&p->mu);
    return r;
}
int plug_runs(struct plug *p)
{
    return p->runs; // EXPECT: shared-state
}

/* ---- Unlocking when the scope ends. ---- */
static void unlock_it(pthread_mutex_t **m) { pthread_mutex_unlock(*m); }
#define GUARD(m) \
    __attribute__((cleanup(unlock_it))) pthread_mutex_t *guard = (m); \
    pthread_mutex_lock(guard)

struct acct { pthread_mutex_t mu; long sum; long n; int a, b, c; };

long acct_get(struct acct *a) { GUARD(&a->mu); return a->sum; }
void acct_add(struct acct *a, long v) { GUARD(&a->mu); a->sum += v; a->n++; }
void acct_zero(struct acct *a) { GUARD(&a->mu); a->sum = 0; a->n = 0; }
void acct_move(struct acct *a, struct acct *b, long v)
{
    pthread_mutex_lock(&a->mu);
    pthread_mutex_lock(&b->mu);
    a->sum -= v;
    b->sum += v;
    pthread_mutex_unlock(&b->mu);
    pthread_mutex_unlock(&a->mu);
}
void acct_bonus(struct acct *a)
{
    { GUARD(&a->mu); a->n++; }
    a->sum++; // EXPECT: shared-state
}

/* ---- Work taken off a queue belongs to whoever took it. ---- */
struct work { struct work *next; int arg; int result; };
static pthread_mutex_t qm = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t qc = PTHREAD_COND_INITIALIZER;
static struct work *queue;
static int queued;

void work_put(int arg)
{
    struct work *w = calloc(1, sizeof *w);
    if (!w)
        return;
    w->arg = arg;
    pthread_mutex_lock(&qm);
    w->next = queue;
    queue = w;
    queued++;
    pthread_cond_signal(&qc);
    pthread_mutex_unlock(&qm);
}

static struct work *work_take(void)
{
    struct work *w;
    pthread_mutex_lock(&qm);
    while (queue == NULL)
        pthread_cond_wait(&qc, &qm);
    w = queue;
    queue = w->next;
    queued--;
    pthread_mutex_unlock(&qm);
    return w;
}

void work_run(void)
{
    struct work *w = work_take();
    w->result = w->arg * 2;
    w->next = NULL;
    printf("%d\n", w->result);
    free(w);
}

int work_pending(void)
{
    int n;
    pthread_mutex_lock(&qm);
    n = queued;
    pthread_mutex_unlock(&qm);
    return n;
}

int work_any(void)
{
    return queue != NULL; // EXPECT: shared-state
}
