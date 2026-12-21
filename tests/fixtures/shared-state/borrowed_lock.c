/* A lock held while a field of some other object is read says nothing about
 * the field, unless somebody changes the field under it. */
#include <pthread.h>

struct view { int limit; int *extra; int load; };
struct check { pthread_mutex_t mu; struct view *view; int steps; };

void view_setup(struct view *v, int *extra)
{
    v->limit = 10;
    v->extra = extra;
    v->load = 0; // EXPECT: shared-state
}

void check_start(struct check *c)
{
    pthread_mutex_lock(&c->mu);
    if (c->view->limit > 0 && c->view->extra)
        c->steps = 1;
    c->view->load++;
    pthread_mutex_unlock(&c->mu);
}

void check_step(struct check *c)
{
    pthread_mutex_lock(&c->mu);
    if (c->steps < c->view->limit && c->view->extra)
        c->steps++;
    c->view->load++;
    pthread_mutex_unlock(&c->mu);
}

void check_stop(struct check *c)
{
    pthread_mutex_lock(&c->mu);
    if (c->steps == c->view->limit || !c->view->extra)
        c->steps = 0;
    c->view->load--;
    pthread_mutex_unlock(&c->mu);
}
