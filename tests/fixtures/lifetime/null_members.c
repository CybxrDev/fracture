// Freeing NULL does nothing: a function that frees two things also frees the
// second if the first is NULL.
#include <stdlib.h>
#include <string.h>

struct options {
    char *user;
    char *ciphers;
};

static void drop(struct options *o)
{
    free(o->user);
    free(o->ciphers);
}

int replace(struct options *o, const char *ciphers)
{
    o->user = NULL;
    drop(o);
    if (ciphers != NULL)
        o->ciphers = strdup(ciphers);
    return o->ciphers[0]; // EXPECT: lifetime
}

int replace_always(struct options *o, const char *ciphers)
{
    o->user = NULL;
    drop(o);
    if ((o->ciphers = strdup(ciphers)) == NULL)
        return -1;
    return o->ciphers[0];
}
