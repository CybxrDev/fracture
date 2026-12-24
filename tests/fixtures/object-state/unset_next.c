/* Lists of new nodes: the last one must end the list. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct alias {
    char *name;
    char *dir;
    struct alias *next;
};

/* the first node ends the list, the ones after it do not */
static struct alias *first, *last;

int load(FILE *f)
{
    char line[80];
    while (fgets(line, sizeof line, f)) {
        if (first == NULL) {
            if ((first = last = malloc(sizeof *first)) == NULL)
                exit(1);
            last->name = strdup(line);
            last->next = NULL;
        } else {
            struct alias *a = malloc(sizeof *a);
            if (a == NULL)
                exit(1);
            a->name = strdup(line);
            last->next = a;
            last = a;
        }
    }
    return 0;
}

const char *find(const char *name)
{
    struct alias *a = first;
    while (a) {
        if (strcmp(a->name, name) == 0)
            return a->name;
        a = a->next; // EXPECT: object-state
    }
    return NULL;
}

/* the same, but every node ends the list until the next one comes */
struct good {
    char *name;
    struct good *next;
};
static struct good *gfirst, *glast;

int gload(FILE *f)
{
    char line[80];
    while (fgets(line, sizeof line, f)) {
        struct good *a = malloc(sizeof *a);
        if (a == NULL)
            exit(1);
        a->name = strdup(line);
        if (gfirst == NULL)
            gfirst = a;
        else
            glast->next = a;
        glast = a;
        a->next = NULL;
    }
    return 0;
}

const char *gfind(const char *name)
{
    struct good *a;
    for (a = gfirst; a; a = a->next)
        if (strcmp(a->name, name) == 0)
            return a->name;
    return NULL;
}

/* the end is set once, after the loop, before anybody can look */
struct late {
    int n;
    struct late *next;
};
struct lates {
    struct late *head;
};

int lates_fill(struct lates *l, int n)
{
    struct late *tail = NULL;
    while (n-- > 0) {
        struct late *x = malloc(sizeof *x);
        if (x == NULL)
            exit(1);
        x->n = n;
        if (tail == NULL)
            l->head = x;
        else
            tail->next = x;
        tail = x;
    }
    if (tail != NULL)
        tail->next = NULL;
    return 0;
}

int lates_sum(struct lates *l)
{
    int sum = 0;
    struct late *x;
    for (x = l->head; x; x = x->next)
        sum += x->n;
    return sum;
}

/* a list closed by a pointer to its last link */
struct tailed {
    int n;
    struct tailed *next;
};
struct queue {
    struct tailed *head;
    struct tailed **end;
};

void queue_add(struct queue *q, int n)
{
    struct tailed *x = malloc(sizeof *x);
    if (x == NULL)
        exit(1);
    x->n = n;
    *q->end = x;
    q->end = &x->next;
    *q->end = NULL;
}

int queue_sum(struct queue *q)
{
    int sum = 0;
    struct tailed *x;
    for (x = q->head; x; x = x->next)
        sum += x->n;
    return sum;
}
