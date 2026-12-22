// The head of a tail queue points into its last element. Which one that is
// depends on what was added and removed, which is not followed exactly: the two
// reports about `collect` and `offer` are false, and must be weak ones.
#include <stdlib.h>
#include <sys/queue.h>

struct key {
    TAILQ_ENTRY(key) next;
    int kind;
    int tried;
};
TAILQ_HEAD(keys, key);

struct auth {
    struct keys keys;
};

static void collect(struct auth *a, const int *kinds, int n)
{
    struct key *k, *tmp;
    struct keys files;
    int i;

    TAILQ_INIT(&files);
    TAILQ_INIT(&a->keys);
    for (i = 0; i < n; i++) {
        if ((k = calloc(1, sizeof(*k))) == NULL)
            exit(1);
        k->kind = kinds[i];
        TAILQ_INSERT_TAIL(&files, k, next);
    }
    for (k = TAILQ_FIRST(&files); k; k = tmp) {
        tmp = TAILQ_NEXT(k, next);
        if (k->kind == 1) {
            TAILQ_REMOVE(&files, k, next);
            TAILQ_INSERT_TAIL(&a->keys, k, next);
        } else if (k->kind == 2) {
            TAILQ_REMOVE(&files, k, next);
            free(k);
        }
    }
    TAILQ_CONCAT(&a->keys, &files, next); // EXPECT: lifetime
}

int offer(struct auth *a, const int *kinds, int n)
{
    struct key *k;
    collect(a, kinds, n);
    while ((k = TAILQ_FIRST(&a->keys))) {
        if (k->tried++) // EXPECT: lifetime
            return 0;
        TAILQ_REMOVE(&a->keys, k, next);
        TAILQ_INSERT_TAIL(&a->keys, k, next);
    }
    return 1;
}

/* Leaves the queue as it was. */
static void drop_first(struct auth *a)
{
    struct key *k = TAILQ_FIRST(&a->keys);
    if (k != NULL)
        free(k);
}

int offer_next(struct auth *a)
{
    struct key *k;
    drop_first(a);
    while ((k = TAILQ_FIRST(&a->keys))) {
        if (k->tried++) // EXPECT: lifetime
            return 0;
        TAILQ_REMOVE(&a->keys, k, next);
        TAILQ_INSERT_TAIL(&a->keys, k, next);
    }
    return 1;
}
