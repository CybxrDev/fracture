// Untrusted indexes and loop limits.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

struct table {
    int used;
    int slots[64];
};

int direct(FILE *f, struct table *t) {
    uint16_t i;
    if (fread(&i, sizeof i, 1, f) != 1)
        return -1;
    return t->slots[i]; // EXPECT: trust-boundary
}

int written(FILE *f, struct table *t) {
    uint16_t i;
    if (fread(&i, sizeof i, 1, f) != 1)
        return -1;
    t->slots[i] = 1; // EXPECT: trust-boundary
    return 0;
}

int reduced(FILE *f, struct table *t) {
    uint16_t i;
    if (fread(&i, sizeof i, 1, f) != 1)
        return -1;
    return t->slots[i % 64] + t->slots[i & 63];
}

int loop_limit(int fd, struct table *t) {
    uint32_t n, i;
    if (read(fd, &n, sizeof n) != sizeof n)
        return -1;
    for (i = 0; i < n; i++)
        t->slots[i] = 0; // EXPECT: trust-boundary
    return 0;
}

int loop_limit_checked(int fd, struct table *t) {
    uint32_t n, i;
    if (read(fd, &n, sizeof n) != sizeof n)
        return -1;
    if (n > 64)
        n = 64;
    for (i = 0; i < n; i++)
        t->slots[i] = 0;
    return 0;
}

int loop_checks_itself(int fd, struct table *t) {
    uint32_t n, i;
    if (read(fd, &n, sizeof n) != sizeof n)
        return -1;
    for (i = 0; i < n && i < 64; i++)
        t->slots[i] = 0;
    return 0;
}

int allocated_to_fit(int fd) {
    uint16_t n, i;
    int *a, r;
    if (read(fd, &n, sizeof n) != sizeof n)
        return -1;
    a = calloc(n, sizeof *a);
    if (!a)
        return -1;
    for (i = 0; i < n; i++)
        a[i] = i;
    r = a[0];
    free(a);
    return r;
}

// The number of bytes read is not chosen by whoever wrote them.
int terminated(int fd) {
    char line[100];
    ssize_t n = read(fd, line, sizeof line - 1);
    if (n < 0)
        return -1;
    line[n] = 0;
    return line[0];
}

// The address of an element is not an access.
int *address(FILE *f, struct table *t) {
    uint16_t i;
    if (fread(&i, sizeof i, 1, f) != 1)
        return NULL;
    return &t->slots[i];
}
