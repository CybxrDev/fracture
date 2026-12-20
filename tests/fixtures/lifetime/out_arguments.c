/* A library function that stores new memory through a pointer argument, here
 * behind a wrapper as most projects have one. */
#define _GNU_SOURCE
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void format(char **out, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    if (vasprintf(out, fmt, ap) < 0)
        exit(1);
    va_end(ap);
}

/* Freed and made again in each round. */
void each(char **names, int n)
{
    char *path;
    int i;
    for (i = 0; i < n; i++) {
        format(&path, "%s.pub", names[i]);
        puts(path);
        free(path);
    }
}

/* Made only once. */
void once(char **names, int n)
{
    char *path;
    int i;
    format(&path, "%s.pub", names[0]);
    for (i = 0; i < n; i++) {
        puts(path); // EXPECT: lifetime
        free(path);
    }
}

/* The old string is freed after the new one is built from it. */
char *join(char **names, int n)
{
    char *all = strdup(""), *old;
    int i;
    for (i = 0; i < n; i++) {
        old = all;
        format(&all, "%s,%s", old, names[i]);
        free(old);
    }
    return all;
}

void use_join(char **names, int n)
{
    char *s = join(names, n);
    printf("%s", s);
    free(s);
}

/* The new string goes elsewhere: the old one is freed in every round, and
 * returned. */
char *join_badly(char **names, int n)
{
    char *all = strdup(""), *old, *next;
    int i;
    for (i = 0; i < n; i++) {
        old = all;
        format(&next, "%s,%s", old, names[i]);
        free(old); // EXPECT: lifetime
        free(next);
    }
    return all;
}

void use_join_badly(char **names, int n)
{
    char *s = join_badly(names, n);
    printf("%s", s); // EXPECT: lifetime
}
