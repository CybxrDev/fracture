/* One helper that fails, with callers that do not care about the state. */
#include <stdlib.h>

enum { NEW, CALLED, GREETED, KEYED, OPEN, FAILED, GONE };
struct link { int state; int half; int seen; char *name; };

int say(struct link *l) { l->name[0] = 0; l->seen++; return 0; }

int greet(struct link *l) { if (l->state != CALLED) { l->state = FAILED; return -1; } l->state = GREETED; return 0; }
int keys(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int opened(struct link *l) { if (l->state != KEYED) { l->state = FAILED; return -1; } l->state = OPEN; return say(l); }
int resumed(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = OPEN; return 0; }
int talk(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } return say(l); }
int again(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int early(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } return say(l); }

static int step(struct link *l, int r) { if (r < 0) l->state = FAILED; return r; }
int w1(struct link *l) { return step(l, l->seen); }
int w2(struct link *l) { return step(l, l->seen + 1); }
int w3(struct link *l) { return step(l, l->seen + 2); }
int failed(struct link *l) { if (l->state == FAILED) return 1; return 0; }

/* this one just goes there */
int skips(struct link *l)
{
    if (l->seen > 3)
        return -1;
    l->state = OPEN; // EXPECT: object-state
    return 0;
}
