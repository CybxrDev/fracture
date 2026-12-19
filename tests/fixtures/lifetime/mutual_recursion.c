/* Two functions that call each other and both free the same global. Following the
 * free from one to the other must come to an end. */
#include <stdlib.h>

char *pending;

static int parse_list(int depth);

static int parse_item(int depth)
{
    if (depth < 8)
        return parse_list(depth + 1); // EXPECT: lifetime
    free(pending);
    return 0;
}

static int parse_list(int depth)
{
    if (depth < 9)
        return parse_item(depth + 1);
    free(pending);
    return 0;
}

int parse_message(void)
{
    pending = malloc(16);
    return parse_list(0);
}
