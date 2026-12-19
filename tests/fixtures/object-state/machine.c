/* A state machine whose steps are ordinary functions. */
#include <stdlib.h>
#include <string.h>

enum { START, HELLO, KEYS, READY, CLOSED };
struct peer { int state; int seen; int sent; char *id; };

int on_hello(struct peer *p)
{
    if (p->state != START)
        return -1;
    p->state = HELLO;
    return 0;
}
int on_keys(struct peer *p)
{
    if (p->state != HELLO)
        return -1;
    p->state = KEYS;
    return 0;
}
int on_finish(struct peer *p)
{
    switch (p->state) {
    case KEYS:
        p->state = READY;
        return 0;
    default:
        return -1;
    }
}
int on_rekey(struct peer *p)
{
    if (p->state == READY)
        p->state = KEYS;
    return 0;
}
int on_skip(struct peer *p)
{
    p->seen++;
    p->state = READY; // EXPECT: object-state
    return 0;
}
int on_data(struct peer *p) { if (p->state != READY) return -1; p->sent++; return 0; }

/* any state may end */
void on_close(struct peer *p) { p->state = CLOSED; }
void on_error(struct peer *p) { p->seen = 0; p->state = CLOSED; }
/* and start again */
void peer_reset(struct peer *p) { p->state = START; p->seen = 0; }
struct peer *peer_new(void)
{
    struct peer *p = calloc(1, sizeof *p);
    if (p)
        p->state = HELLO;
    return p;
}
/* the only caller has looked */
static void enter_keys(struct peer *p) { p->state = KEYS; }
int on_quick(struct peer *p)
{
    if (p->state != START)
        return -1;
    enter_keys(p);
    return 0;
}
/* a test inside a helper */
static int in_state(struct peer *p, int s) { return p->state == s; }
int on_helped(struct peer *p)
{
    if (!in_state(p, KEYS))
        return -1;
    p->state = READY;
    return 0;
}
