/* Beginning and ending are allowed at any time; the steps in between are not. */
#include <stdlib.h>

enum { NEW, CALLED, GREETED, KEYED, OPEN, FAILED, GONE };
struct link { int state; int half; int seen; char *name; };

int say(struct link *l) { l->name[0] = 0; l->seen++; return 0; }

/* where all begins */
void call(struct link *l) { l->seen = 0; l->state = CALLED; }

int greet(struct link *l) { if (l->state != CALLED) { l->state = FAILED; return -1; } l->state = GREETED; return 0; }
int keys(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int opened(struct link *l) { if (l->state != KEYED) { l->state = FAILED; return -1; } l->state = OPEN; return say(l); }
int resumed(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = OPEN; return 0; }
int talk(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } return say(l); }
int again(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } l->state = KEYED; return 0; }
int early(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } return say(l); }
int spoken(struct link *l) { if (l->state != KEYED) { l->state = FAILED; return -1; } return say(l); }
int asked(struct link *l) { if (l->state != CALLED) { l->state = FAILED; return -1; } return say(l); }
int heard(struct link *l) { if (l->state != GREETED) { l->state = FAILED; return -1; } l->state = KEYED; return say(l); }
int waited(struct link *l) { if (l->state != KEYED) { l->state = FAILED; return -1; } l->state = OPEN; return say(l); }
int sent(struct link *l) { if (l->state != OPEN) { l->state = FAILED; return -1; } l->state = KEYED; return say(l); }

/* what is over is never continued, only noticed */
void drop(struct link *l) { l->seen = 0; l->state = GONE; }
void leave(struct link *l) { if (l->state != OPEN) return; l->state = GONE; }
int gone(struct link *l) { if (l->state == GONE) return 1; return 0; }

/* this one just goes there */
int skips(struct link *l)
{
    if (l->seen > 3)
        return -1;
    l->state = OPEN; // EXPECT: object-state
    return 0;
}
