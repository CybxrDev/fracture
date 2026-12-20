/* Mismatches that need a program of their own. */
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

struct item {
    int size;
    char *name;
};

/* NULL only when memory runs out. */
struct item *item_new(const char *name)
{
    struct item *it = malloc(sizeof *it);
    if (!it)
        return NULL;
    it->size = (int)strlen(name);
    it->name = strdup(name);
    return it;
}

int first_size(const char *name)
{
    struct item *it = item_new(name);
    return it->size;
}

/* Two pointers, two lines: a crash at one does not show the other. */
struct item *lookup(int key)
{
    static struct item only = { 3, "only" };
    return key == 1 ? &only : NULL;
}

int both(int a, int b)
{
    int n = lookup(a)->size;
    n += item_new("x")->size;
    return n + b;
}

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int total;

void total_add(int n)
{
    pthread_mutex_lock(&lock);
    total += n;
    pthread_mutex_unlock(&lock);
}

void total_drop(int n)
{
    pthread_mutex_lock(&lock);
    total -= n;
    pthread_mutex_unlock(&lock);
}

void total_clear(void)
{
    pthread_mutex_lock(&lock);
    total = 0;
    pthread_mutex_unlock(&lock);
}

void total_double(void)
{
    total = total * 2;
}

static void *worker(void *arg)
{
    int i;
    for (i = 0; i < 1000; i++)
        total_add(1);
    return arg;
}

static int racing(void)
{
    pthread_t t;
    int i;
    if (pthread_create(&t, NULL, worker, NULL) != 0)
        return 1;
    for (i = 0; i < 1000; i++)
        total_double();
    return pthread_join(t, NULL);
}

int main(int argc, char **argv)
{
    if (argc < 2)
        return 2;
    if (!strcmp(argv[1], "race"))
        return racing();
    if (!strcmp(argv[1], "both"))
        return both(2, 0);
    total_drop(1);
    total_clear();
    return first_size(argv[1]) + both(1, 1);
}
