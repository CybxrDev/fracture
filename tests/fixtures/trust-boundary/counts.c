// Numbers that say how much there is, and numbers found in the data.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static long fill(int fd, char *to, size_t n) {
    long got = recv(fd, to, n, 0);
    if (got == 0)
        return -1;
    return got;
}

int terminated(int fd) {
    char line[256];
    long n = fill(fd, line, sizeof line - 1);
    if (n < 0)
        return -1;
    line[n] = 0;
    return line[0];
}

// Fills the buffer too, but returns a number that was in it.
static uint32_t message(int fd, unsigned char *to, size_t n) {
    if (recv(fd, to, n, 0) != (ssize_t)n)
        return 0;
    return (uint32_t)to[0] << 24 | (uint32_t)to[1] << 16 | (uint32_t)to[2] << 8 | to[3];
}

int announced(int fd) {
    unsigned char line[256];
    uint32_t n = message(fd, line, sizeof line);
    line[n] = 0; // EXPECT: trust-boundary
    return line[0];
}

static int line(FILE *f, char *to, int n) {
    if (!fgets(to, n, f))
        return 0;
    return strlen(to);
}

int chomp(FILE *f) {
    char s[80];
    int n = line(f, s, sizeof s);
    while (n > 0 && s[n - 1] <= ' ')
        n--;
    s[n] = 0;
    return s[0];
}

// A string and its length, then the length and a smaller buffer.
static int send_all(int fd, const char *s, size_t n) { return write(fd, s, n); }

int say(int fd) {
    char *s = getenv("GREETING");
    return s ? send_all(fd, s, strlen(s)) : -1;
}

static void put(char *to, const char *s, size_t n) {
    memcpy(to, s, n); // EXPECT: trust-boundary
}

int keep(void) {
    static char kept[16];
    char *s = getenv("GREETING");
    if (s)
        put(kept, s, strlen(s));
    return kept[0];
}

// One call hands out a block and its size.
static int block(int fd, char **p, uint32_t *n) {
    struct {
        uint32_t size;
    } head;
    if (recv(fd, &head, sizeof head, 0) != sizeof head)
        return -1;
    if (!(*p = malloc(head.size))) // EXPECT: trust-boundary
        return -1;
    if (recv(fd, *p, head.size, 0) < 0)
        return -1;
    *n = head.size;
    return 0;
}

static int echo(int fd, const char *p, uint32_t n) { return write(fd, p, n); }

int same_block(int in, int out) {
    char *p;
    uint32_t n;
    if (block(in, &p, &n))
        return -1;
    return echo(out, p, n);
}

static int echo_other(int fd, const char *p, uint32_t n) {
    return write(fd, p, n); // EXPECT: trust-boundary
}

int other_block(int in, int out, const char *greeting) {
    char *p;
    uint32_t n;
    if (block(in, &p, &n))
        return -1;
    return echo_other(out, greeting, n);
}

// Text from an unknown place is parsed, which is not decoding.
int level(const char *text, const int *levels) {
    int n = 0;
    if (sscanf(text, "%d", &n) != 1)
        return 0;
    return levels[n];
}

int level_from_outside(const int *levels) {
    char *text = getenv("LEVEL");
    int n = 0;
    if (!text || sscanf(text, "%d", &n) != 1)
        return 0;
    return levels[n]; // EXPECT: trust-boundary
}
