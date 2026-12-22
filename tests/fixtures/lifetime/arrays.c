// Going through an array: each round frees another element.
#include <stdlib.h>

#define MALLOCED 1

struct point {
    int kind;
    int *digits;
};

void point_free(struct point *p)
{
    if (!p)
        return;
    if (p->kind == 3) // EXPECT: lifetime
        free(p->digits);
    free(p);
}

void free_all(struct point **val)
{
    struct point **v;
    if (val != NULL) {
        for (v = val; *v != NULL; v++)
            point_free(*v);
        free(val);
    }
}

void free_first_only(struct point **val, int n)
{
    struct point **v = val;
    int i;
    for (i = 0; i < n; i++) {
        if (*v != NULL)
            point_free(*v);
    }
    free(val);
}

int first_kind_after_all(struct point **val)
{
    struct point **v;
    for (v = val; *v != NULL; v++)
        point_free(*v);
    v = val;
    return (*v)->kind; // EXPECT: lifetime
}

/* The first member is an array: one of its elements is never the whole. */
struct num {
    int *d;
    int flags;
};

struct item {
    struct num vals[16];
    struct item *prev, *next;
};

static void num_free(struct num *n)
{
    int own = n->flags & MALLOCED;
    free(n->d);
    n->d = NULL;
    if (own)
        free(n);
}

void item_finish(struct item *head)
{
    unsigned int loop = 0;
    struct num *n = head->vals;
    while (loop++ < 16) {
        if (n->d)
            num_free(n);
        n++;
    }
    free(head);
}

int item_finish_badly(struct item *head)
{
    unsigned int loop = 0;
    struct num *n = head->vals;
    while (loop++ < 16) {
        if (n->d)
            num_free(n);
        n++;
    }
    free(head);
    return head->vals[0].flags; // EXPECT: lifetime
}
