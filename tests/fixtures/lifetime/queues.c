/* A callee takes objects off a queue and frees them. */
#include <stdlib.h>
#include <sys/queue.h>

struct packet {
    TAILQ_ENTRY(packet) next;
    int type;
};
struct state {
    TAILQ_HEAD(, packet) outgoing;
    struct packet *last;
};
struct conn {
    struct state *state;
};

int transmit(struct conn *c, int type);

/* Unlinks each before freeing it. */
int drain(struct conn *c)
{
    struct state *state = c->state;
    struct packet *p;
    while ((p = TAILQ_FIRST(&state->outgoing))) {
        TAILQ_REMOVE(&state->outgoing, p, next);
        free(p);
        if (transmit(c, 1) != 0)
            return -1;
    }
    return 0;
}

int first_type(struct conn *c)
{
    drain(c);
    if (TAILQ_FIRST(&c->state->outgoing) == NULL)
        return 0;
    return TAILQ_FIRST(&c->state->outgoing)->type;
}

/* Does not. */
int drop_first(struct conn *c)
{
    struct packet *p = TAILQ_FIRST(&c->state->outgoing);
    if (p == NULL)
        return -1;
    free(p);
    return 0;
}

int first_type_after_drop(struct conn *c)
{
    drop_first(c);
    if (TAILQ_FIRST(&c->state->outgoing) == NULL)
        return 0;
    return TAILQ_FIRST(&c->state->outgoing)->type; // EXPECT: lifetime
}
