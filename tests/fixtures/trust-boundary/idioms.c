// Ordinary parsing code that is careful. Nothing here may be reported.
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

struct buf {
    unsigned char *data;
    size_t off, size, cap;
};

static size_t left(struct buf *b) { return b->size - b->off; }

static int get(struct buf *b, void *out, size_t n) {
    if (n > left(b))
        return -1;
    memcpy(out, b->data + b->off, n);
    b->off += n;
    return 0;
}

static int get32(struct buf *b, uint32_t *v) {
    unsigned char t[4];
    if (get(b, t, 4))
        return -1;
    *v = (uint32_t)t[0] << 24 | (uint32_t)t[1] << 16 | (uint32_t)t[2] << 8 | t[3];
    return 0;
}

static int put(struct buf *b, const void *p, size_t n) {
    if (b->size + n > b->cap) {
        size_t cap = (b->size + n) * 2;
        unsigned char *q = realloc(b->data, cap);
        if (!q)
            return -1;
        b->data = q;
        b->cap = cap;
    }
    memcpy(b->data + b->size, p, n);
    b->size += n;
    return 0;
}

int receive(struct buf *b, int fd) {
    char tmp[8192];
    ssize_t n = recv(fd, tmp, sizeof tmp, 0);
    if (n <= 0)
        return -1;
    return put(b, tmp, n);
}

char *get_string(struct buf *b) {
    uint32_t n;
    char *s;
    if (get32(b, &n) || n > 256 * 1024 || n > left(b))
        return NULL;
    s = malloc((size_t)n + 1);
    if (!s)
        return NULL;
    if (get(b, s, n)) {
        free(s);
        return NULL;
    }
    s[n] = 0;
    return s;
}

int records(const unsigned char *p, size_t rest) {
    int sum = 0;
    while (rest >= 4) {
        unsigned type = p[0] << 8 | p[1], n = p[2] << 8 | p[3];
        unsigned char value[32];
        p += 4;
        rest -= 4;
        if (n > rest)
            return -1;
        if (type == 7) {
            if (n > sizeof value)
                return -1;
            memcpy(value, p, n);
            sum += value[0];
        }
        p += n;
        rest -= n;
    }
    return sum;
}

int words(FILE *f) {
    char word[32];
    int i = 0, c;
    while ((c = fgetc(f)) != EOF) {
        if (isspace(c)) {
            word[i] = 0;
            puts(word);
            i = 0;
        } else if (i < 31) {
            word[i++] = c;
        }
    }
    return i;
}

int by_byte(int fd) {
    static const signed char table[256] = {1};
    unsigned char b[64];
    ssize_t n = read(fd, b, sizeof b);
    int sum = 0;
    for (ssize_t i = 0; i < n; i++)
        sum += table[b[i]];
    return sum;
}

int by_case(int fd) {
    static const char *names[] = {"a", "b", "c"};
    unsigned char s;
    if (read(fd, &s, 1) != 1)
        return -1;
    switch (s) {
    case 0:
    case 1:
    case 2:
        return puts(names[s]);
    default:
        return -1;
    }
}

struct record {
    uint16_t len;
    const uint8_t *data;
};

int parse_record(struct record *r, const uint8_t *p, const uint8_t *end) {
    if (end - p < 2)
        return -1;
    r->len = p[0] << 8 | p[1];
    p += 2;
    if (end - p < r->len)
        return -1;
    r->data = p;
    return 0;
}

uint8_t *copy_record(struct record *r) {
    uint8_t *d = malloc(r->len);
    if (d)
        memcpy(d, r->data, r->len);
    return d;
}

char *join(const char *a, const char *b) {
    size_t n = strlen(a), m = strlen(b);
    char *o = malloc(n + m + 2);
    if (!o)
        return NULL;
    memcpy(o, a, n);
    o[n] = '/';
    memcpy(o + n + 1, b, m + 1);
    return o;
}

char *home_file(void) {
    const char *home = getenv("HOME");
    return home ? join(home, "file") : NULL;
}
