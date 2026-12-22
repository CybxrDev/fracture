/* A string is searched, copied, and the copy is searched for the same. */
#include <stdlib.h>
#include <string.h>

static char *copy_of(const char *s)
{
    size_t n = strlen(s) + 1;
    char *p = malloc(n);
    if (p == NULL)
        abort();
    return memcpy(p, s, n);
}

/* Gives back something else than what it was handed. */
static char *setting_for(const char *s)
{
    char *p = getenv(s);
    if (p == NULL)
        abort();
    return p;
}

int split_checked(const char *in)
{
    char *p, *own;
    if (strchr(in, '@') == NULL)
        return 0;
    own = copy_of(in);
    p = strchr(own, '@');
    *p = '\0'; // EXPECT: nullness
    free(own);
    return 1;
}

int split_unchecked(const char *in)
{
    char *own = copy_of(in);
    char *p = strchr(own, '@');
    *p = '\0'; // EXPECT: nullness
    free(own);
    return 1;
}

int split_other(const char *in)
{
    char *p, *own;
    if (strchr(in, '@') == NULL)
        return 0;
    own = setting_for(in);
    p = strchr(own, '@');
    *p = '\0'; // EXPECT: nullness
    return 1;
}
