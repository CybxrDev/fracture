// A callee reads a line, measures it, and returns the length by pointer.
#include <stdio.h>
#include <string.h>

static int read_line(FILE *f, char *buf, size_t size, size_t *len, size_t *lines) {
    while (fgets(buf, size, f)) {
        size_t n;
        (*lines)++;
        if (buf[0] == '\0')
            continue;
        n = strlen(buf);
        if (buf[n - 1] == '\n' || feof(f)) {
            *len = n;
            return 0;
        }
    }
    return -1;
}

int entries(FILE *f) {
    char line[1024];
    size_t len = 0, lines = 0, i;
    int spaces = 0;
    while (read_line(f, line, sizeof line, &len, &lines) == 0) {
        if (line[len - 1] == '\n')
            len--;
        if (line[len] == '\r')
            line[len] = '\0';
        for (i = 0; i < len; i++)
            spaces += line[i] == ' ';
    }
    return spaces;
}

// The same length, but the room is that of another array.
int longest(FILE *f) {
    char line[1024], first[64];
    size_t len = 0, lines = 0;
    if (read_line(f, line, sizeof line, &len, &lines))
        return -1;
    memcpy(first, line, len); // EXPECT: trust-boundary
    return first[0];
}
int mark(FILE *f) {
    char line[1024], seen[64];
    size_t len = 0, lines = 0;
    if (read_line(f, line, sizeof line, &len, &lines))
        return -1;
    seen[len] = 1; // EXPECT: trust-boundary
    return seen[0];
}

// Two lines and the length of the second.
static int read_pair(FILE *f, char *a, char *b, size_t size, size_t *len) {
    if (!fgets(a, 1024, f) || !fgets(b, size, f))
        return -1;
    *len = strlen(b);
    return 0;
}
int second(FILE *f) {
    char a[1024], b[64];
    size_t len;
    if (read_pair(f, a, b, sizeof b, &len))
        return -1;
    b[len] = '.';
    return b[0];
}
int first_by_second(FILE *f) {
    char a[64], b[1024];
    size_t len;
    if (read_pair(f, b, a, sizeof b, &len))
        return -1;
    b[len] = '.'; // EXPECT: trust-boundary
    return b[0];
}
