/* Set later by somebody else, or read under a condition: perhaps wrong. */
#include <stdlib.h>
#include <string.h>

/* a setter that callers may or may not have used */
struct sock { int fd; void (*done)(int); };

struct sock *sock_new(int fd)
{
    struct sock *s = malloc(sizeof *s);
    if (s == NULL)
        return NULL;
    s->fd = fd;
    return s;
}
void sock_on_done(struct sock *s, void (*done)(int)) { s->done = done; }
void sock_finish(struct sock *s)
{
    s->done(s->fd); // EXPECT: object-state
}

/* a flag was looked at, but it does not say that the field is set */
struct entry { int flags; int stamp; };
static struct entry *entries;
void entry_add(int flags)
{
    struct entry *e = malloc(sizeof *e);
    if (e == NULL)
        return;
    e->flags = flags;
    entries = e;
}
int entry_age(int now)
{
    if (entries->flags & 4)
        return now - entries->stamp; // EXPECT: object-state
    return 0;
}

/* an allocator of its own that keeps blocks, and does not clear them */
struct block { char *at; size_t left; };
void *block_get(struct block *b, size_t n)
{
    char *p = b->at;
    if (b->left < n)
        return NULL;
    b->at += n;
    b->left -= n;
    return p;
}
struct part { int x; int y; };
static struct part *part;
void part_add(struct block *b)
{
    struct part *p = block_get(b, sizeof *p);
    if (p == NULL)
        return;
    p->x = 1;
    part = p;
}
int part_use(void)
{
    return part->x + part->y; // EXPECT: object-state
}

/* the same without any setter: nothing makes up for it */
struct plain { int x; int y; };
static struct plain *plain;
void plain_add(void)
{
    struct plain *p = malloc(sizeof *p);
    if (p == NULL)
        return;
    p->x = 1;
    plain = p;
}
int plain_use(void)
{
    return plain->x + plain->y; // EXPECT: object-state
}

/* a marker for the end: every reader compares with it, but only a person can
   tell that this is why nothing else is set */
struct tree {
    int black;
    struct tree *left, *right;
};
struct root {
    struct tree *top, *end;
};

int root_init(struct root *r)
{
    struct tree *end = malloc(sizeof *end);
    if (end == NULL)
        return -1;
    end->black = 1;
    r->top = end;
    r->end = end;
    return 0;
}

int tree_count(struct tree *t, struct tree *end)
{
    int n = 1;
    if (t == end)
        return 0;
    n += tree_count(t->left, end); // EXPECT: object-state
    n += tree_count(t->right, end); // EXPECT: object-state
    return n;
}

int root_count(struct root *r)
{
    return tree_count(r->top, r->end);
}

/* set and read under the same option */
extern int show_owner;
struct row { int size; int owner; };
static struct row *row;
void row_add(int size, int owner)
{
    struct row *r = malloc(sizeof *r);
    if (r == NULL)
        return;
    r->size = size;
    if (show_owner)
        r->owner = owner;
    row = r;
}
int row_width(void)
{
    int n = row->size;
    if (show_owner)
        n += row->owner; // EXPECT: object-state
    return n;
}
