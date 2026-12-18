/* More ways, and three that are not found yet. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct ent {
    char *name;
    char *val;
    struct ent *next;
    int type;
};

struct tab {
    struct ent **v;
    int n;
    struct ent e;
    char *cur;
};
static struct ent *head;

void ent_free(struct ent *e)
{
    if (e) {
        free(e->name);
        free(e->val);
        free(e);
    }
}

int a1(struct tab *t, int i)
{
    ent_free(t->v[i]);
    return t->v[i]->type;
}

int a2(struct tab *t)
{
    free(t->e.name);
    return t->e.name[0]; // EXPECT: lifetime
}

int a3(struct tab *t)
{
    struct ent c = t->e;
    free(c.name);
    return t->e.name[0]; // EXPECT: lifetime
}

static struct ent *find(const char *k)
{
    struct ent *e;
    for (e = head; e; e = e->next)
        if (!strcmp(e->name, k))
            return e;
    return NULL;
}

int a4(void)
{
    struct ent *e = find("a");
    if (!e)
        return 0;
    ent_free(e);
    return head ? head->type : 0;
}

int a5(char *s)
{
    char *t = strchr(s, '=');
    free(s);
    return t ? t[1] : 0;
}

struct ops {
    void (*done)(struct ent *);
};
static struct ops ops = {ent_free};

int a6(struct ent *e)
{
    ops.done(e);
    return e->type; // EXPECT: lifetime
}

int a7(struct ent *e, int n)
{
    switch (n) {
    case 1:
        ent_free(e);
        break;
    case 2:
        e->type = 1;
    }
    return e->type; // EXPECT: lifetime
}

int a8(struct ent *e)
{
    int err = 0;
    if (e->type > 3) {
        err = 1;
        ent_free(e);
    }
    if (err)
        printf("%s\n", e->name); // EXPECT: lifetime
    return err;
}

void a9(char *p)
{
    free(p);
    printf("%s\n", p); // EXPECT: lifetime
}
