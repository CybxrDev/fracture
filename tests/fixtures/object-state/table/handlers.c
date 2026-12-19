/* Handlers that only a table names. */
#include "proto.h"

int on_greet(int type, void *ctx)
{
    struct session *s = ctx;
    if (s->phase != P_NONE)
        return -1;
    s->phase = P_GREETED;
    return 0;
}
int on_key(int type, void *ctx)
{
    struct session *s = ctx;
    if (s->phase != P_GREETED)
        return -1;
    s->phase = P_KEYED;
    return 0;
}
int on_open(int type, void *ctx)
{
    struct session *s = ctx;
    if (s->phase != P_KEYED)
        return -1;
    s->phase = P_OPEN;
    return 0;
}
/* advances without a look */
int on_jump(int type, void *ctx)
{
    struct session *s = ctx;
    s->phase = P_OPEN; // EXPECT: object-state
    return 0;
}
int on_login(int type, void *ctx)
{
    struct session *s = ctx;
    if (s->phase != P_OPEN)
        return -1;
    s->authed = 1;
    return run_command(s, 0);
}
int on_exec(int type, void *ctx)
{
    struct session *s = ctx;
    if (s->phase < P_OPEN)
        return -1;
    return run_command(s, type);
}
/* does what others guard */
int on_exec_early(int type, void *ctx)
{
    struct session *s = ctx;
    return run_command(s, type); // EXPECT: object-state
}
/* does nothing that matters */
int on_ping(int type, void *ctx)
{
    struct session *s = ctx;
    s->packets++;
    return 0;
}
