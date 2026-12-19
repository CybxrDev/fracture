#include "proto.h"

static const handler table[] = {
    0, on_greet, on_key, on_open, on_login, on_jump, on_ping, on_exec, on_exec_early,
};

int run_command(struct session *s, int c)
{
    s->name[c] = 0;
    s->authed++;
    return 0;
}

int dispatch(struct session *s, int type)
{
    if (type <= 0 || type > 8)
        return -1;
    return table[type](type, s);
}
