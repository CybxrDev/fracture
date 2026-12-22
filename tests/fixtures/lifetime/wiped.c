// A clean-up that ends by clearing the whole object, in a function of its own.
#include <stdlib.h>
#include <string.h>

struct verify {
    int flags;
    char *certs;
    char *imprint;
    char *name;
};

static void verify_init(struct verify *v)
{
    if (v == NULL)
        abort();
    memset(v, 0, sizeof(struct verify));
}

/* Clears as many bytes as a pointer has. */
static void verify_init_badly(struct verify *v)
{
    if (v == NULL)
        abort();
    memset(v, 0, sizeof(v));
}

static void verify_cleanup(struct verify *v)
{
    free(v->certs);
    free(v->imprint);
    verify_init(v);
}

static void verify_cleanup_badly(struct verify *v)
{
    free(v->certs); // EXPECT: lifetime
    verify_init_badly(v);
}

int verify_set(struct verify *v, const char *name)
{
    verify_cleanup(v);
    v->flags = 1;
    if ((v->name = strdup(name)) == NULL)
        goto err;
    if ((v->imprint = strdup(name)) == NULL)
        goto err;
    return 0;
err:
    verify_cleanup(v);
    return -1;
}

int verify_set_badly(struct verify *v, const char *name)
{
    verify_cleanup_badly(v);
    v->flags = 1;
    if ((v->name = strdup(name)) == NULL)
        goto err;
    return 0;
err:
    verify_cleanup_badly(v);
    return -1;
}

/* Only one of the objects is cleared. */
int verify_two(struct verify *v, struct verify *w)
{
    verify_cleanup(v);
    free(w->certs);
    verify_init(v);
    return w->certs[0]; // EXPECT: lifetime
}
