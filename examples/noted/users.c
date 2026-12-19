#include "noted.h"

#include <string.h>

static struct user users[] = {
    { "ada", 100 },
    { "grace", 200 },
};

/* The user, or NULL if there is none of that name. */
struct user *user_find(const char *name)
{
    size_t i;
    for (i = 0; i < sizeof users / sizeof users[0]; i++)
        if (strcmp(users[i].name, name) == 0)
            return &users[i];
    return NULL;
}
