/* A clean-up function that frees the object itself only if a flag says that it was
 * allocated on its own. For a member of a larger object the flag must say no. */
#include <stdlib.h>

#define MALLOCED 1

struct num { int flags; int *digits; };
struct base { int count; };
struct pair { struct base b; struct num x; struct num y; };

void num_free(struct num *n)
{
    free(n->digits);
    n->digits = NULL;
    if (n->flags & MALLOCED)
        free(n);
}

void unref(struct base *b)
{
    if (b->count == 1)
        free(b);
    else
        b->count = 1;
}

int members(struct pair *p)
{
    num_free(&p->x);
    num_free(&p->y);
    return p->b.count;
}

int variable(void)
{
    struct num n = { 0, NULL };
    num_free(&n);
    return n.flags;
}

int on_its_own(struct num *n)
{
    num_free(n);
    return n->flags; // EXPECT: lifetime
}

int first_member(struct pair *p)
{
    unref(&p->b);
    return p->x.flags; // EXPECT: lifetime
}

struct pool { struct pool *next; struct num vals[16]; };

void through_a_pointer(struct pool *p)
{
    struct num *n = p->vals;
    for (int i = 0; i < 16; i++) {
        if (n->digits)
            num_free(n);
        n++;
    }
}

int pointer_to_a_member(struct pair *p)
{
    struct num *n = &p->y;
    num_free(n);
    return n->flags;
}

int member_or_not(struct pair *p, struct num *other)
{
    struct num *n = other ? other : &p->y;
    num_free(n);
    return n->flags; // EXPECT: lifetime
}
