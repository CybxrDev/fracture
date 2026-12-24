// `sizeof` of an array where its number of elements is meant.
#include <stddef.h>

static const char *const names[] = {"none", "slow", "fast"};
static const char letters[] = "nsf";

const char *name_of(unsigned kind) {
    if (kind < sizeof names) // EXPECT: trust-boundary
        return names[kind];
    return "?";
}

const char *name_of_entry(unsigned kind) {
    if (kind < sizeof names / sizeof names[0])
        return names[kind];
    return "?";
}

// Bytes are their own number.
char letter_of(unsigned kind) {
    return kind < sizeof letters ? letters[kind] : '?';
}

static long sum(const long *v, size_t n) {
    long out = 0;
    for (size_t i = 0; i < n; i++)
        out += v[i];
    return out;
}

long sum_of_bytes(void) {
    long v[4] = {1, 2, 3, 4};
    return sum(v, sizeof v); // EXPECT: trust-boundary
}

long sum_of_entries(void) {
    long v[4] = {1, 2, 3, 4};
    return sum(v, sizeof v / sizeof *v);
}
