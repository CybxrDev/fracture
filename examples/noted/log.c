#include "noted.h"

#include <stdio.h>
#include <stdlib.h>

/* Formats a line of any length. Allocates. */
void log_line(const char *what, const char *who)
{
    size_t n = (size_t)snprintf(NULL, 0, "noted: %s: %s\n", what, who) + 1;
    char *line = malloc(n);
    if (!line)
        return;
    snprintf(line, n, "noted: %s: %s\n", what, who);
    fputs(line, stderr);
    free(line);
}
