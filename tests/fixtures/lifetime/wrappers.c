/* Functions that free what they are given, and callers that go on using it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct item {
    int n;
    char *name;
};

static void release(void *p)
{
    free(p); // EXPECT: lifetime
}

static void release_twice_removed(struct item *it)
{
    struct item *alias = it;
    if (alias == NULL)
        return;
    release(alias);
}

int use_after_wrapper(struct item *it)
{
    release_twice_removed(it);
    return it->n; // EXPECT: lifetime
}

void second_free(struct item *it)
{
    release(it);
    free(it); // EXPECT: lifetime
}

void second_free_through_copy(void)
{
    char *a = malloc(10);
    char *b = a;
    release(a);
    puts("bye");
    release(b);
}

int read_name(struct item *it)
{
    return it->name[0]; // EXPECT: lifetime
}

int callee_uses_it(struct item *it)
{
    release_twice_removed(it);
    return read_name(it);
}

char *interior(char *line)
{
    char *end = line + 4;
    release(line);
    *end = 0; // EXPECT: lifetime
    return NULL;
}

/* Frees only its own copy, but on one path that is the argument itself. */
int sometimes_a_copy(char *s, int copy)
{
    char *work = s;
    if (copy)
        work = strdup(s);
    if (work == NULL)
        return -1;
    puts(work);
    free(work);
    return 0;
}

int may_have_been_the_original(void)
{
    char *s = malloc(8);
    int c;
    if (!s)
        return 0;
    sometimes_a_copy(s, 0);
    c = s[0]; // EXPECT: lifetime
    return c;
}

/* ---- safe ---- */

int it_was_a_copy(void)
{
    char *s = malloc(8);
    int c;
    if (!s)
        return 0;
    sometimes_a_copy(s, 1);
    c = s[0];
    free(s);
    return c;
}

int copy_or_not(char *s, int copy)
{
    char *work = s;
    int n;
    if (copy)
        work = strdup(s);
    if (!work)
        return 0;
    n = work[0];
    if (work != s)
        free(work);
    return n + s[1];
}

int own_copy_only(char *s, int copy)
{
    char *work = s, *mine = NULL;
    int n;
    if (copy) {
        mine = strdup(s);
        if (!mine)
            return 0;
        work = mine;
    }
    n = work[0];
    free(mine);
    return n + s[1];
}

int read_before(struct item *it)
{
    int n = it->n;
    release_twice_removed(it);
    return n;
}

void reuse_variable(struct item *it)
{
    release(it);
    it = malloc(sizeof *it);
    if (!it)
        return;
    it->n = 1;
    free(it);
}

void fresh_each_time(char **names, int n)
{
    int i;
    for (i = 0; i < n; i++) {
        char *copy = strdup(names[i]);
        if (!copy)
            continue;
        puts(copy);
        release(copy);
    }
}

void checked_flag(char *p, int done)
{
    int freed = 0;
    if (done) {
        free(p);
        freed = 1;
    }
    if (!freed)
        p[0] = 1;
}

void same_condition(char *p, int own)
{
    if (own)
        release(p);
    if (!own)
        p[0] = 1;
}
