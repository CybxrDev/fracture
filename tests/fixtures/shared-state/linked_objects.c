/* Recursion over linked objects that each have a lock. The locks a function may
 * touch must not multiply with every link it can follow. */
#include <pthread.h>

struct node {
    pthread_mutex_t lock;
    int hits;
    struct node *up, *left, *right, *peer;
};

void visit(struct node *n, int depth)
{
    if (!n || depth == 0)
        return;
    pthread_mutex_lock(&n->lock);
    n->hits++;
    visit(n->up, depth - 1);
    visit(n->left, depth - 1);
    visit(n->right, depth - 1);
    visit(n->peer, depth - 1);
    pthread_mutex_unlock(&n->lock);
}

void reset(struct node *n)
{
    pthread_mutex_lock(&n->lock);
    n->hits = 0;
    pthread_mutex_unlock(&n->lock);
}

int take(struct node *n)
{
    int h;
    pthread_mutex_lock(&n->lock);
    h = n->hits;
    n->hits = 0;
    pthread_mutex_unlock(&n->lock);
    return h;
}

void bump(struct node *n)
{
    visit(n, 3);
    n->hits++; // EXPECT: shared-state
}

/* Who holds the lock is asked of the callers, and this one calls itself with another
 * object each time. */
static void touch(struct node *n)
{
    n->hits++;
    if (n->up)
        touch(n->up);
}

void touch_locked(struct node *n)
{
    pthread_mutex_lock(&n->lock);
    touch(n);
    pthread_mutex_unlock(&n->lock);
}
