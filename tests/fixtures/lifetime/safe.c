/* Common ways of freeing memory that are correct. */
#include <stdlib.h>
#include <string.h>
#include <sys/queue.h>

struct node {
    struct node *next;
    char *key;
    int refs;
    TAILQ_ENTRY(node) link;
    LIST_ENTRY(node) entry;
    SLIST_ENTRY(node) single;
};
TAILQ_HEAD(nodes, node);
LIST_HEAD(list, node);
SLIST_HEAD(slist, node);

struct table {
    struct node *head;
    struct node *slots[16];
    struct nodes all;
    struct list some;
    struct slist few;
    char *data;
    size_t len, cap;
};

static struct table *shared;
static int users;
static struct nodes queue = TAILQ_HEAD_INITIALIZER(queue);

static void node_free(struct node *n)
{
    if (!n)
        return;
    free(n->key);
    n->key = NULL;
    free(n);
}

void free_all(struct table *t)
{
    struct node *n, *next;
    for (n = t->head; n; n = next) {
        next = n->next;
        node_free(n);
    }
    t->head = NULL;
}

void pop_all(struct table *t)
{
    while (t->head) {
        struct node *n = t->head;
        t->head = n->next;
        node_free(n);
    }
}

int remove_key(struct table *t, const char *key)
{
    struct node *n, *prev = NULL;
    for (n = t->head; n; prev = n, n = n->next) {
        if (strcmp(n->key, key) == 0) {
            if (prev)
                prev->next = n->next;
            else
                t->head = n->next;
            node_free(n);
            return 1;
        }
    }
    return 0;
}

int remove_indirect(struct table *t, const char *key)
{
    struct node **p = &t->head;
    while (*p) {
        struct node *n = *p;
        if (strcmp(n->key, key) == 0) {
            *p = n->next;
            node_free(n);
            return 1;
        }
        p = &n->next;
    }
    return 0;
}

void queue_drain(struct table *t)
{
    struct node *n;
    while ((n = TAILQ_FIRST(&t->all)) != NULL) {
        TAILQ_REMOVE(&t->all, n, link);
        node_free(n);
    }
    while (!LIST_EMPTY(&t->some)) {
        n = LIST_FIRST(&t->some);
        LIST_REMOVE(n, entry);
        node_free(n);
    }
    while (!SLIST_EMPTY(&t->few)) {
        n = SLIST_FIRST(&t->few);
        SLIST_REMOVE_HEAD(&t->few, single);
        node_free(n);
    }
    while ((n = TAILQ_FIRST(&queue))) {
        TAILQ_REMOVE(&queue, n, link);
        node_free(n);
    }
}

static void detach(struct node *n)
{
    TAILQ_REMOVE(&queue, n, link);
}

void queue_drain_by_helper(void)
{
    struct node *n;
    while ((n = TAILQ_FIRST(&queue))) {
        detach(n);
        node_free(n);
    }
}

void free_slots(struct table *t)
{
    int i;
    for (i = 0; i < 16; i++) {
        node_free(t->slots[i]);
        t->slots[i] = NULL;
    }
    free(t);
}

int grow(struct table *t)
{
    char *bigger = realloc(t->data, t->cap * 2);
    if (!bigger) {
        free(t->data);
        t->data = NULL;
        return -1;
    }
    t->data = bigger;
    t->cap *= 2;
    return 0;
}

static void *xrealloc(void *p, size_t n)
{
    void *q = realloc(p, n);
    if (!q)
        abort();
    return q;
}

void append(struct table *t, char c)
{
    if (t->len == t->cap)
        t->data = xrealloc(t->data, t->cap += 16);
    t->data[t->len++] = c;
}

int grow_in_place(char **buf, size_t n)
{
    char *old = *buf;
    *buf = realloc(old, n);
    if (*buf == NULL) {
        free(old);
        return -1;
    }
    (*buf)[0] = 0;
    return 0;
}

/* Reference counts: the caller's own reference keeps the object alive. */
void node_unref(struct node *n)
{
    if (n && --n->refs == 0)
        node_free(n);
}

void node_put(struct node *n)
{
    if (n->refs > 1) {
        n->refs--;
        return;
    }
    node_free(n);
}

int counted(struct node *n)
{
    n->refs++;
    node_unref(n);
    node_put(n);
    return n->refs;
}

void table_release(void)
{
    if (--users > 0)
        return;
    free(shared);
}

int table_size(void)
{
    table_release();
    return shared ? (int)shared->len : 0;
}

/* The container owns the node now. */
static void push(struct table *t, struct node *n)
{
    n->next = t->head;
    t->head = n;
}

int insert(struct table *t, const char *key)
{
    struct node *n = calloc(1, sizeof *n);
    if (!n)
        return -1;
    n->key = strdup(key);
    if (!n->key) {
        free(n);
        return -1;
    }
    push(t, n);
    n->refs = 1;
    return 0;
}

static void freep(char **p)
{
    free(*p);
    *p = NULL;
}

int cleared_by_callee(struct table *t)
{
    char *local = malloc(4);
    freep(&t->data);
    freep(&local);
    free(t->data);
    free(local);
    return t->len > 0;
}

void table_free(struct table **tp)
{
    struct table *t = *tp;
    if (!t)
        return;
    free_all(t);
    free(t->data);
    free(t);
    *tp = NULL;
}

int main(void)
{
    struct table *t = calloc(1, sizeof *t);
    if (!t)
        return 1;
    shared = calloc(1, sizeof *shared);
    insert(t, "a");
    append(t, 'x');
    table_free(&t);
    free(shared);
    return t != NULL;
}
