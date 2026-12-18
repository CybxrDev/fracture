#include <stdlib.h>
#include <string.h>
#include "session.h"

static void key_free(struct key *k)
{
    if (k == NULL)
        return;
    free(k->data); // EXPECT: lifetime
    free(k);
}

int key_import(struct session *s, const char *text)
{
    struct key *k = s->key;
    if (strlen(text) < 4) {
        key_free(k);
        return -1;
    }
    k->bits = text[0];
    return 0;
}

void session_destroy(struct session *s)
{
    key_free(s->key);
    s->key = NULL;
    free(s);
}
