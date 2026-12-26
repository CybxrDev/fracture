// A limit on a quotient, product or remainder of a value limits the value.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static unsigned number(int fd) {
    uint32_t n;
    return read(fd, &n, sizeof n) == sizeof n ? n : 0;
}

int by_words(int fd) {
    static int table[256];
    const unsigned size = 4;
    unsigned n = number(fd), words = n / size;
    if (words >= 64)
        return -1;
    return table[n];
}

// As many entries as words, but the index counts bytes.
int by_words_wrong(int fd) {
    static int table[64];
    const unsigned size = 4;
    unsigned n = number(fd), words = n / size;
    if (words >= 64)
        return -1;
    return table[n]; // EXPECT: trust-boundary
}

// At least one whole word, so 4 can be taken away.
void after_the_first(int fd, const char *from) {
    char to[64];
    unsigned n = number(fd);
    if (n > 60 || n / 4 < 1)
        return;
    memcpy(to, from, n - 4);
    write(1, to, sizeof to);
}

void after_the_second(int fd, const char *from) {
    char to[64];
    unsigned n = number(fd);
    if (n > 60 || n / 4 < 1)
        return;
    memcpy(to, from, n - 8); // EXPECT: trust-boundary
    write(1, to, sizeof to);
}

// The rest is not 0, so neither is the value.
void before_the_last(int fd, const char *from) {
    char to[64];
    unsigned n = number(fd);
    if (n > 60 || n % 4 == 0)
        return;
    memcpy(to, from, n - 1);
    write(1, to, sizeof to);
}

void before_the_last_wrong(int fd, const char *from) {
    char to[64];
    unsigned n = number(fd);
    if (n > 60 || n % 4 == 1)
        return;
    memcpy(to, from, n - 1); // EXPECT: trust-boundary
    write(1, to, sizeof to);
}
