/* Locks and objects reached in less direct ways. */
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- One object of the program, behind a pointer. ---- */
struct reg {
    pthread_mutex_t mu;
    int users;
    char *path;
    int ready;
    char name[32];
};
static struct reg *reg;

int reg_start(void)
{
    reg = malloc(sizeof *reg);
    if (!reg)
        return -1;
    memset(reg, 0, sizeof *reg);
    pthread_mutex_init(&reg->mu, NULL);
    reg->users = 0;
    reg->path = NULL;
    return 0;
}
void reg_use(void)
{
    pthread_mutex_lock(&reg->mu);
    reg->users++;
    snprintf(reg->name, sizeof reg->name, "%d", reg->users);
    pthread_mutex_unlock(&reg->mu);
}
void reg_path(const char *p)
{
    struct reg *r = reg;
    pthread_mutex_lock(&r->mu);
    free(r->path);
    r->path = strdup(p);
    r->users++;
    strcpy(r->name, p);
    pthread_mutex_unlock(&r->mu);
}
void reg_leave(void)
{
    pthread_mutex_lock(&reg->mu);
    reg->users--;
    free(reg->path);
    reg->path = NULL;
    strcpy(reg->name, "");
    pthread_mutex_unlock(&reg->mu);
}
void reg_print(void)
{
    puts(reg->path); // EXPECT: shared-state
}
void reg_name(const char *n)
{
    strcpy(reg->name, n); // EXPECT: shared-state
}
void reg_stop(void)
{
    pthread_mutex_destroy(&reg->mu);
    free(reg->path);
    free(reg);
    reg = NULL;
}

/* ---- Created once, tested again under the lock. ---- */
struct pal { int color; };
static pthread_mutex_t pal_mu = PTHREAD_MUTEX_INITIALIZER;
static struct pal *pal;
static int pal_made;

struct pal *pal_get(void)
{
    if (pal == NULL) { // EXPECT: shared-state
        pthread_mutex_lock(&pal_mu);
        if (pal == NULL) {
            pal = calloc(1, sizeof *pal);
            pal_made++;
        }
        pthread_mutex_unlock(&pal_mu);
    }
    return pal;
}
void pal_drop(void)
{
    pthread_mutex_lock(&pal_mu);
    free(pal);
    pal = NULL;
    pthread_mutex_unlock(&pal_mu);
}

/* ---- Counters read for a report, and a flag. ---- */
struct stats {
    int kind;
    pthread_mutex_t mu;
    unsigned long in, out;
    volatile int stop;
};
void stats_in(struct stats *s, int n)
{
    pthread_mutex_lock(&s->mu);
    s->in += n;
    if (n == 0)
        s->stop = 1;
    pthread_mutex_unlock(&s->mu);
}
void stats_out(struct stats *s, int n)
{
    pthread_mutex_lock(&s->mu);
    s->out += n;
    if (n == 0)
        s->stop = 1;
    pthread_mutex_unlock(&s->mu);
}
void stats_zero(struct stats *s)
{
    pthread_mutex_lock(&s->mu);
    s->in = s->out = 0;
    s->stop = 0;
    pthread_mutex_unlock(&s->mu);
}
void stats_copy(struct stats *s, struct stats *to)
{
    struct stats tmp;
    pthread_mutex_lock(&s->mu);
    tmp.in = s->in;
    tmp.out = s->out;
    pthread_mutex_unlock(&s->mu);
    printf("%lu %lu\n", tmp.in, tmp.out);
}
void stats_print(struct stats *s)
{
    printf("%lu\n", s->in); // EXPECT: shared-state
}

/* ---- The lock is found by a function. ---- */
struct room { int seats; int taken; int id; struct room *next; int more[4]; };
static pthread_mutex_t room_locks[8];
static pthread_mutex_t *lock_for(int id) { return &room_locks[id % 8]; }

void room_sit(struct room *r)
{
    pthread_mutex_t *m = lock_for(r->id);
    pthread_mutex_lock(m);
    r->taken++;
    pthread_mutex_unlock(m);
}

/* ---- A wrapper that says no by returning zero. ---- */
struct chan { pthread_mutex_t mu; int open; int depth; void *data; int pad[4]; };

static int chan_enter(struct chan *c)
{
    if (c == NULL)
        return 0;
    if (pthread_mutex_lock(&c->mu) != 0)
        return 0;
    if (c->open)
        return 1;
    pthread_mutex_unlock(&c->mu);
    return 0;
}
static void chan_exit(struct chan *c) { pthread_mutex_unlock(&c->mu); }

int chan_push(struct chan *c, void *p)
{
    if (!chan_enter(c))
        return -1;
    c->data = p;
    c->depth++;
    chan_exit(c);
    return 0;
}
int chan_shut(struct chan *c)
{
    int ok = chan_enter(c);
    if (!ok)
        return -1;
    c->open = 0;
    c->depth = 0;
    chan_exit(c);
    return 0;
}
int chan_pop(struct chan *c, void **p)
{
    if (chan_enter(c)) {
        *p = c->data;
        c->data = NULL;
        c->depth--;
        chan_exit(c);
        return 0;
    }
    return -1;
}
int chan_pop_wrong(struct chan *c, void **p)
{
    if (chan_enter(c)) {
        *p = c->data;
        chan_exit(c);
        c->depth--; // EXPECT: shared-state
        return 0;
    }
    return -1;
}

/* ---- Recursive helpers, entered with the lock. ---- */
struct node { struct node *l, *r; int n; int m[5]; };
struct tree { pthread_mutex_t mu; struct node *top; int count; int x[4]; };

static int walk(struct node *n) { return n ? n->n + walk(n->l) + walk(n->r) : 0; }
static void bump(struct node *n)
{
    if (!n)
        return;
    n->n++;
    bump(n->l);
    bump(n->r);
}
int tree_sum(struct tree *t)
{
    int r;
    pthread_mutex_lock(&t->mu);
    r = walk(t->top);
    pthread_mutex_unlock(&t->mu);
    return r;
}
void tree_bump(struct tree *t)
{
    pthread_mutex_lock(&t->mu);
    bump(t->top);
    t->top->n = 0;
    pthread_mutex_unlock(&t->mu);
}
void tree_poke(struct tree *t)
{
    pthread_mutex_lock(&t->mu);
    t->top->l->n = 4;
    pthread_mutex_unlock(&t->mu);
}
int tree_first(struct tree *t)
{
    pthread_mutex_lock(&t->mu);
    pthread_mutex_unlock(&t->mu);
    return t->top->n; // EXPECT: shared-state
}

/* ---- An object that holds a lock only for one of its fields. ---- */
struct mix { pthread_mutex_t mu; int guarded; int own; int z[4]; };
void mix_a(struct mix *m) { m->own++; pthread_mutex_lock(&m->mu); m->guarded++; pthread_mutex_unlock(&m->mu); }
void mix_b(struct mix *m) { m->own--; pthread_mutex_lock(&m->mu); m->guarded--; pthread_mutex_unlock(&m->mu); }
void mix_c(struct mix *m) { m->own = 0; pthread_mutex_lock(&m->mu); m->guarded = 0; pthread_mutex_unlock(&m->mu); }

/* ---- A lock kept across a function that saves and restores it. ---- */
static void mix_pause(struct mix *m, int ms)
{
    pthread_mutex_unlock(&m->mu);
    printf("%d\n", ms);
    pthread_mutex_lock(&m->mu);
}
void mix_long(struct mix *m)
{
    pthread_mutex_lock(&m->mu);
    m->guarded++;
    mix_pause(m, 5);
    m->guarded--;
    pthread_mutex_unlock(&m->mu);
}
