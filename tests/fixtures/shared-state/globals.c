/* A global lock, threads started through a wrapper, and one thread before
 * and after the others. */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

struct entry {
    int id;
    int hits;
    struct entry *next;
};

static pthread_mutex_t table_mu = PTHREAD_MUTEX_INITIALIZER;
static struct entry *table;
static int entries;
static int served;
static int generation;

static void enter(pthread_mutex_t *m) { pthread_mutex_lock(m); }
static void leave(pthread_mutex_t *m) { pthread_mutex_unlock(m); }

static struct entry *find(int id)
{
    struct entry *e;
    for (e = table; e; e = e->next)
        if (e->id == id)
            return e;
    return NULL;
}

void add(int id)
{
    struct entry *e = malloc(sizeof *e);
    if (!e)
        return;
    e->id = id;
    e->hits = 0;
    enter(&table_mu);
    e->next = table;
    table = e;
    entries++;
    leave(&table_mu);
}

void hit(int id)
{
    struct entry *e;
    enter(&table_mu);
    e = find(id);
    if (e)
        e->hits++;
    served++;
    leave(&table_mu);
}

void drop_first(void)
{
    struct entry *e;
    enter(&table_mu);
    e = table;
    if (e) {
        e->hits = -1;
        table = e->next;
        entries--;
    }
    served++;
    leave(&table_mu);
    free(e);
}

void reset_hits(void)
{
    struct entry *e;
    enter(&table_mu);
    for (e = table; e; e = e->next)
        e->hits = 0;
    served = 0;
    leave(&table_mu);
}

int count(void)
{
    int n;
    enter(&table_mu);
    n = entries;
    leave(&table_mu);
    return n;
}

static void *worker(void *arg)
{
    int i;
    for (i = 0; i < 100; i++)
        hit(i);
    entries = 0; // EXPECT: shared-state
    return arg;
}

static void start(void *(*run)(void *), pthread_t *t)
{
    if (pthread_create(t, NULL, run, NULL) != 0)
        abort();
}

static void load(void)
{
    entries = 0;
    served = 0;
    table = NULL;
}

int main(void)
{
    pthread_t t[2];
    int i;

    /* Nobody else is running yet. */
    load();
    served = 1;
    add(1);
    for (i = 0; i < 2; i++)
        start(worker, &t[i]);
    table = NULL; // EXPECT: shared-state
    for (i = 0; i < 2; i++)
        pthread_join(t[i], NULL);
    /* Nor any more. */
    served++;
    printf("%d %d %d\n", served, entries, generation);
    return 0;
}
