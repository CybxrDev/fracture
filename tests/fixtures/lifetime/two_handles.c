/* One variable holds the caller's handle or one of our own, and a flag tells
 * which, before and after. */
#include <stdlib.h>
#include <string.h>

struct link {
    int state;
    char *name;
};

int probe;

/* The log is so large that few ways through a function can be kept apart. */
#define EIGHT(DO, x) DO(x##0) DO(x##1) DO(x##2) DO(x##3) DO(x##4) DO(x##5) DO(x##6) DO(x##7)
#define ALL(DO)                                                                                \
    EIGHT(DO, a) EIGHT(DO, b) EIGHT(DO, c) EIGHT(DO, d) EIGHT(DO, e) EIGHT(DO, f)              \
    EIGHT(DO, g) EIGHT(DO, h) EIGHT(DO, i) EIGHT(DO, j) EIGHT(DO, k)
#define MEMBER(x) char *x;
#define CLEAR(x) free(notes.x); notes.x = NULL;
struct { ALL(MEMBER) } notes;

static void note(const char *what)
{
    ALL(CLEAR)
    notes.a0 = strdup(what);
}

static struct link *link_new(void)
{
    return calloc(1, sizeof(struct link));
}

static void link_close(struct link *l)
{
    if (l == NULL)
        return;
    free(l->name); // EXPECT: lifetime
    free(l);
}

static int link_name(struct link *l, const char *name)
{
    char *own = strdup(name);
    if (own == NULL)
        return -1;
    free(l->name);
    l->name = own;
    return 0;
}

static int show(struct link *l, int first)
{
    note("show");
    if (l->name == NULL)
        return 0;
    l->state = first;
    return 1;
}

int list_all(struct link *l, char **names, int n)
{
    int i, ok = 1;
    for (i = 0; i < n; i++) {
        struct link *use;
        if (probe) {
            use = link_new();
            if (use == NULL || link_name(use, names[i]) == -1)
                exit(1);
        } else {
            if (link_name(l, names[i]) == -1)
                exit(1);
            use = l;
        }
        if (!show(use, i == 0))
            ok = 0;
        if (probe)
            link_close(use);
    }
    return ok;
}

/* closes the wrong one */
int list_all_badly(struct link *l, char **names, int n)
{
    int i, ok = 1;
    for (i = 0; i < n; i++) {
        struct link *use;
        if (probe) {
            use = link_new();
            if (use == NULL || link_name(use, names[i]) == -1)
                exit(1);
        } else {
            if (link_name(l, names[i]) == -1)
                exit(1);
            use = l;
        }
        if (!show(use, i == 0))
            ok = 0;
        if (!probe)
            link_close(use);
    }
    return ok;
}

int run(char **names, int n)
{
    struct link *l = link_new();
    int ok;
    if (l == NULL)
        return -1;
    ok = list_all(l, names, n);
    l->state = 0;
    link_close(l);
    return ok;
}
