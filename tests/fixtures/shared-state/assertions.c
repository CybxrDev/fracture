/* A read that only decides whether to abort changes nothing. */
#include <pthread.h>
#include <stdlib.h>

#define REQUIRE(x) do { if (!(x)) abort(); } while (0)

struct fetch { pthread_mutex_t mu; int pending; int sent; int refs; };

void fetch_add(struct fetch *f)
{
    pthread_mutex_lock(&f->mu);
    f->pending++;
    f->sent = 1;
    pthread_mutex_unlock(&f->mu);
}

void fetch_done(struct fetch *f)
{
    pthread_mutex_lock(&f->mu);
    f->pending--;
    f->sent = 0;
    pthread_mutex_unlock(&f->mu);
}

void fetch_reset(struct fetch *f)
{
    pthread_mutex_lock(&f->mu);
    f->pending = 0;
    f->sent = 0;
    pthread_mutex_unlock(&f->mu);
}

void fetch_check(struct fetch *f)
{
    REQUIRE(f->pending == 0);
}

void fetch_finish(struct fetch *f)
{
    pthread_mutex_lock(&f->mu);
    fetch_check(f);
    pthread_mutex_unlock(&f->mu);
}

void fetch_drop(struct fetch *f)
{
    fetch_check(f);
    f->refs--;
}

int fetch_idle(struct fetch *f)
{
    if (f->pending == 0) // EXPECT: shared-state
        return 1;
    return 0;
}

/* The claim checked is acted on later. */
void fetch_next(struct fetch *f)
{
    REQUIRE(f->sent == 1); // EXPECT: shared-state
    pthread_mutex_lock(&f->mu);
    f->sent = 0;
    pthread_mutex_unlock(&f->mu);
}
