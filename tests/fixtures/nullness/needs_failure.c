/* Both can return NULL on an ordinary path. For `make_item` that takes a
   failed allocation, for `find_item` only the input. */
#include <stdlib.h>
#include <string.h>

struct item {
    struct item *next;
    char *text;
    int size;
};

/* Refuses nonsense, and runs out of memory. */
void *get_memory(int size)
{
    if (size <= 0)
        return NULL;
    return malloc(size);
}

struct item *make_item(const char *text)
{
    struct item *i = get_memory(sizeof(*i));

    if (i == NULL)
        return NULL;
    memset(i, 0, sizeof(*i));
    i->text = get_memory(strlen(text) + 1);
    if (i->text == NULL) {
        free(i);
        return NULL;
    }
    strcpy(i->text, text);
    return i;
}

struct item *find_item(struct item *all, const char *text)
{
    for (; all; all = all->next)
        if (strcmp(all->text, text) == 0)
            return all;
    return NULL;
}

int add(struct item **all, const char *text)
{
    struct item *i = make_item(text);

    i->next = *all; // EXPECT: nullness
    *all = i;
    return 0;
}

int add_checked(struct item **all, const char *text)
{
    struct item *i = make_item(text);

    if (i == NULL)
        return -1;
    i->next = *all;
    *all = i;
    return 0;
}

int resize(struct item *all, const char *text, int size)
{
    find_item(all, text)->size = size; // EXPECT: nullness
    return 0;
}

int resize_checked(struct item *all, const char *text, int size)
{
    struct item *i = find_item(all, text);

    if (i == NULL)
        return -1;
    i->size = size;
    return 0;
}
