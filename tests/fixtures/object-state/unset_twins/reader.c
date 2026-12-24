/* Two files with a private structure of the same name but other fields. */
#include "slot.h"
#include <stdlib.h>

struct ctx { int x; int limit; };

int reader_init(struct slot *s)
{
    struct ctx *c = malloc(sizeof *c);
    if (c == NULL)
        return -1;
    c->x = 1;
    c->limit = 10;
    s->priv = c;
    return 0;
}

int reader_run(struct slot *s)
{
    struct ctx *c = s->priv;
    return c->x < c->limit;
}
