/* Three uses after free that look alike. A report about one says nothing about
 * the others. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct item { int id; char name[16]; };
int finish(struct item *it, int bad)
{
    if (bad) {
        free(it);
        return -1;
    }
    it->id++;
    return 0;
}
int first(struct item *it, int bad)
{
    if (finish(it, bad) != 0)
        return it->id;
    return 0;
}
int second(struct item *it, int bad)
{
    if (finish(it, bad) != 0)
        return it->id;
    return 0;
}
int other(struct item *it)
{
    free(it);
    return it->id;
}
int main(int argc, char **argv)
{
    struct item *it = calloc(1, sizeof *it);
    const char *m = argc > 1 ? argv[1] : "";
    if (!it) return 1;
    if (!strcmp(m, "first")) return first(it, 1);
    if (!strcmp(m, "second")) return second(it, 1);
    if (!strcmp(m, "other")) return other(it);
    free(it);
    return 0;
}
