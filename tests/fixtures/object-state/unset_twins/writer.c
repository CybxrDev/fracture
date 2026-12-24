#include "slot.h"
#include <stdlib.h>

struct ctx { int x; int pad; };

int writer_init(struct slot *s)
{
    struct ctx *c = malloc(sizeof *c);
    if (c == NULL)
        return -1;
    c->x = 1;
    c->pad = 0;
    s->priv = c;
    return 0;
}

int writer_run(struct slot *s)
{
    struct ctx *c = s->priv;
    return c->x + c->pad;
}
