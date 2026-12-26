// What is written into one member of a structure, and what is read from it.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct decoder {
    int position, size;
    unsigned char name[4][8];
    unsigned char *lines[4];
    int table[8];
};

// The bytes that came from outside are found again, whichever way they went.
static int fill_name(struct decoder *d, FILE *f, int i) {
    unsigned char *to = d->name[i & 3];
    return fread(to, 1, 8, f) == 8;
}

int by_name(struct decoder *d, FILE *f) {
    if (!fill_name(d, f, 1))
        return -1;
    return d->table[d->name[1][2]]; // EXPECT: trust-boundary
}

static int look_up(struct decoder *d, const unsigned char *line) {
    return d->table[line[3]]; // EXPECT: trust-boundary
}

int by_line(struct decoder *d, FILE *f) {
    int sum = 0;
    d->size = getc(f);
    for (int i = 0; i < 4; i++) {
        unsigned char *line = d->lines[i];
        for (int j = 0; j < 8; j++)
            line[j] = getc(f);
    }
    for (int i = 0; i < 4; i++)
        sum += look_up(d, d->lines[i]);
    return sum;
}
