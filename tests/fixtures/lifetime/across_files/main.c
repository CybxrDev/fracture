#include <stdlib.h>
#include "session.h"

int main(int argc, char **argv)
{
    struct session *s = calloc(1, sizeof *s);
    int i;
    if (!s)
        return 1;
    s->key = calloc(1, sizeof *s->key);
    if (!s->key)
        return 1;
    for (i = 1; i < argc; i++)
        if (key_import(s, argv[i]) != 0)
            break;
    session_destroy(s);
    return 0;
}
