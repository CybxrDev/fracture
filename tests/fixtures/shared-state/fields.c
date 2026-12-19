/* Locks inside the object they protect, taken through wrappers and macros. */
#include <pthread.h>
#include <stdlib.h>

struct session {
    pthread_mutex_t mu;
    int state;
    int uses;
    int limit;
    char *name;
    struct session *next;
};

#define LOCK(s) do { if (pthread_mutex_lock(&(s)->mu)) abort(); } while (0)
#define UNLOCK(s) pthread_mutex_unlock(&(s)->mu)

static void session_lock(struct session *s) { LOCK(s); }
static void session_unlock(struct session *s) { UNLOCK(s); }

/* 1 when locked. */
static int session_try(struct session *s)
{
    if (pthread_mutex_trylock(&s->mu) != 0)
        return 0;
    return 1;
}

void session_open(struct session *s)
{
    LOCK(s);
    s->state = 1;
    s->uses++;
    UNLOCK(s);
}

void session_close(struct session *s)
{
    session_lock(s);
    s->state = 0;
    s->uses--;
    session_unlock(s);
}

int session_poll(struct session *s)
{
    int r = -1;
    if (session_try(s)) {
        r = s->state + s->uses;
        session_unlock(s);
    }
    return r;
}

int session_flip(struct session *s)
{
    struct session *t = s;
    session_lock(t);
    t->state = !s->state;
    if (t->uses > 100) {
        session_unlock(s);
        return -1;
    }
    s->uses++;
    session_unlock(s);
    return 0;
}

void session_bump(struct session *s)
{
    session_lock(s);
    s->uses++;
    if (s->uses > 9)
        s->state = 2;
    session_unlock(s);
}

int session_idle(struct session *s)
{
    int r;
    LOCK(s);
    r = s->uses == 0;
    r &= s->state == 1;
    UNLOCK(s);
    return r;
}

/* No lock at all. */
void session_reset(struct session *s)
{
    s->state = 7; // EXPECT: shared-state
}

/* The failure of the trylock is ignored. */
int session_poll_wrong(struct session *s)
{
    if (!session_try(s))
        s->uses = 0; // EXPECT: shared-state
    else
        session_unlock(s);
    return 0;
}

/* Unlocked too early on one path. */
void session_rename(struct session *s, int keep)
{
    session_lock(s);
    s->uses++;
    if (!keep)
        session_unlock(s);
    s->state = 3; // EXPECT: shared-state
    if (keep)
        session_unlock(s);
}

/* Changed just after the lock was given up. */
void session_leave(struct session *s)
{
    session_lock(s);
    s->uses--;
    session_unlock(s);
    s->state = 0; // EXPECT: shared-state
}

/* The wrong object's lock. */
void session_move(struct session *a, struct session *b)
{
    session_lock(a);
    a->uses--;
    b->uses++; // EXPECT: shared-state
    session_unlock(a);
}

/* Both, in order. */
void session_move_right(struct session *a, struct session *b)
{
    session_lock(a);
    session_lock(b);
    a->uses--;
    b->uses++;
    session_unlock(b);
    session_unlock(a);
}

/* Taken only if the caller has not: nothing can be said. */
void session_touch(struct session *s, int locked)
{
    if (!locked)
        session_lock(s);
    s->uses++;
    if (!locked)
        session_unlock(s);
}

/* `limit` is set once and never changes, so nobody needs the lock. */
int session_limit(struct session *s) { return s->limit; }

int session_full(struct session *s)
{
    int r;
    session_lock(s);
    r = s->uses >= s->limit;
    session_unlock(s);
    return r;
}

/* Walking a list, locking each. */
int session_total(struct session *head)
{
    int n = 0;
    struct session *s;
    for (s = head; s != NULL; s = s->next) {
        session_lock(s);
        n += s->uses;
        session_unlock(s);
    }
    return n;
}
