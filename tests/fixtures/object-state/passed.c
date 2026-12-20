/* A dispatcher that refuses broken sessions only: which step comes next is for
   the handlers to know. */
#include <unistd.h>

enum { NEW, GREETED, KEYED, OPEN, FAILED };
struct peer { int state; int seen; int ok; int fd; char *name; };
typedef int (*handler)(struct peer *, int);

static int fail(struct peer *p) { p->state = FAILED; return -1; }
void timeout(struct peer *p) { p->seen = 0; p->state = FAILED; }
void hangup(struct peer *p) { p->seen = 1; p->state = FAILED; }

static int on_greet(struct peer *p, int n) { if (p->state != NEW) return fail(p); p->state = GREETED; return 0; }
static int on_key(struct peer *p, int n) { if (p->state != GREETED) return fail(p); p->state = KEYED; return 0; }
static int on_open(struct peer *p, int n) { if (p->state != KEYED) return fail(p); p->state = OPEN; return 0; }
static int on_data(struct peer *p, int n) { if (p->state != OPEN) return fail(p); p->name[n] = 0; p->ok++; return 0; }
static int on_rekey(struct peer *p, int n) { if (p->state != OPEN) return fail(p); p->state = KEYED; return 0; }
static int on_welcome(struct peer *p, int n)
{
    p->ok = 1;
    p->state = OPEN; // EXPECT: object-state
    return 0;
}

static const handler handlers[] = { on_greet, on_key, on_open, on_data, on_rekey, on_welcome };

int receive(struct peer *p)
{
    unsigned char c;
    if (p->state == FAILED)
        return -1;
    if (read(p->fd, &c, 1) != 1 || c > 5)
        return -1;
    return handlers[c](p, c);
}
