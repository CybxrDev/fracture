/* Two states of one object: a look at one may do for the other. */
#include <stdlib.h>

enum { NEW, CALLED, GREETED, KEYED, OPEN, FAILED, GONE };
struct link { int state; int half; int seen; char *name; };
enum { H_NONE, H_IN, H_OUT, H_DONE };

int say(struct link *l) { l->name[0] = 0; l->seen++; return 0; }

int greet(struct link *l) { if (l->state != CALLED) { l->state = FAILED; return -1; } l->state = GREETED; return 0; }
int keys(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int opened(struct link *l) { if (l->state != KEYED) { l->state = FAILED; return -1; } l->state = OPEN; return say(l); }
int resumed(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = OPEN; return 0; }
int talk(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } return say(l); }
int again(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int early(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } return say(l); }

/* the other state of the object says that this one is right */
int in(struct link *l) { if (l->half != H_NONE) return -1; l->half = H_IN; l->seen++; return 0; }
int out(struct link *l) { if (l->half != H_IN) return -1; l->half = H_OUT; l->seen++; return 0; }
int done(struct link *l) { if (l->half != H_OUT) return -1; l->half = H_DONE; return 0; }
int by_half(struct link *l)
{
    if (l->half != H_DONE)
        return -1;
    l->state = OPEN;
    return 0;
}
/* a count says nothing about it */
int by_count(struct link *l)
{
    if (l->seen > 3)
        return -1;
    l->state = OPEN; // EXPECT: object-state
    return 0;
}
