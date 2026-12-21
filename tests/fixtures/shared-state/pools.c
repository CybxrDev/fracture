/* Memory from an allocator with its own free lists: only the way it is
 * called shows that the object is new. */
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>

struct piece { struct piece *next; };
struct pool { struct piece *lists[64]; void *(*more)(size_t); };

struct job {
    pthread_mutex_t mu;
    int state;
    int runs;
};

static struct job *jobs[16];
static pthread_mutex_t jobs_mu = PTHREAD_MUTEX_INITIALIZER;

void *pool_get(struct pool *p, size_t n)
{
    struct piece *out;
    if (p->lists[n / 16] == NULL)
        return p->more(n);
    out = p->lists[n / 16];
    p->lists[n / 16] = out->next;
    return out;
}

/* Finds one that others know: the size is only checked. */
void *job_find(int i)
{
    return jobs[i];
}

struct job *job_new(struct pool *p)
{
    struct job *j = pool_get(p, sizeof(*j));
    if (j == NULL)
        return NULL;
    j->state = 0;
    j->runs = 0;
    pthread_mutex_init(&j->mu, NULL);
    return j;
}

struct job *job_named(struct pool *p, int state)
{
    struct job *j = pool_get(p, sizeof(struct job));
    if (j == NULL)
        return NULL;
    j->state = state;
    return j;
}

/* Handed back through a parameter. */
int job_make(struct pool *p, struct job **out)
{
    struct job *j = pool_get(p, sizeof(*j));
    if (j == NULL)
        return -1;
    *out = j;
    return 0;
}

int job_get(int i, struct job **out)
{
    *out = jobs[i];
    return *out ? 0 : -1;
}

struct job *job_start(struct pool *p)
{
    struct job *j = NULL;
    if (job_make(p, &j) != 0)
        return NULL;
    j->state = 1;
    return j;
}

void job_restart(int i)
{
    struct job *j = NULL;
    if (job_get(i, &j) == 0)
        j->state = 1; // EXPECT: shared-state
}

/* Others can find it by the time it is changed. */
struct job *job_late(struct pool *p, int i)
{
    struct job *j = pool_get(p, sizeof(*j));
    if (j == NULL)
        return NULL;
    pthread_mutex_lock(&jobs_mu);
    jobs[i] = j;
    pthread_mutex_unlock(&jobs_mu);
    j->state = 1; // EXPECT: shared-state
    return j;
}

void job_reset(int i)
{
    struct job *j = job_find(i);
    j->state = 0; // EXPECT: shared-state
}

void job_run(struct job *j)
{
    pthread_mutex_lock(&j->mu);
    j->state = 2;
    j->runs++;
    pthread_mutex_unlock(&j->mu);
}

void job_stop(struct job *j)
{
    pthread_mutex_lock(&j->mu);
    if (j->state == 2)
        j->state = 3;
    pthread_mutex_unlock(&j->mu);
}

void job_pause(struct job *j)
{
    pthread_mutex_lock(&j->mu);
    if (j->state != 3)
        j->state = 4;
    pthread_mutex_unlock(&j->mu);
}

int job_state(struct job *j)
{
    int s;
    pthread_mutex_lock(&j->mu);
    s = j->state + j->runs;
    pthread_mutex_unlock(&j->mu);
    return s;
}
