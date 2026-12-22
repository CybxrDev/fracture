// Input stored in one object says nothing about others of the same type.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

struct buf {
    unsigned char *base;
    unsigned int length, used;
    struct buf *next;
};
struct region {
    unsigned char *base;
    unsigned int length;
};

static void buf_init(struct buf *b, void *base, unsigned int length) {
    b->base = base;
    b->length = length;
    b->used = 0;
    b->next = NULL;
}
static void buf_add(struct buf *b, unsigned int n) { b->used += n; }
static void buf_region(const struct buf *b, struct region *r) {
    r->base = b->base;
    r->length = b->used;
}
static int parse(struct buf *b) { return b->used > 3 && b->base[3] == '.'; }

// The length of a string from a file, in a buffer of this function.
int restore(FILE *f) {
    char name[1024], owner[1024];
    struct buf b;
    if (fscanf(f, "%1023s %1023s", name, owner) != 2)
        return -1;
    buf_init(&b, name, strlen(name));
    buf_add(&b, strlen(name));
    if (!parse(&b))
        return -1;
    buf_init(&b, owner, strlen(owner));
    buf_add(&b, strlen(owner));
    return parse(&b);
}

static int number(int code, struct buf *b) {
    if (b->length - b->used < 1)
        return -1;
    b->base[b->used] = '0' + code % 10;
    buf_add(b, 1);
    return 0;
}

int describe(int code) {
    char text[64];
    struct buf b;
    buf_init(&b, text, sizeof text - 1);
    if (number(code, &b))
        return -1;
    text[b.used] = 0;
    return puts(text);
}

int name_region(int code) {
    char text[64], copy[16];
    struct buf b;
    struct region r;
    buf_init(&b, text, sizeof text);
    if (number(code, &b))
        return -1;
    buf_region(&b, &r);
    memcpy(copy, r.base, r.length);
    return copy[0];
}

// The same functions, but this buffer is filled as the input says.
int describe_input(int fd) {
    char text[64];
    unsigned int n;
    struct buf b;
    if (recv(fd, &n, sizeof n, 0) != sizeof n)
        return -1;
    buf_init(&b, text, sizeof text - 1);
    buf_add(&b, n);
    text[b.used] = 0; // EXPECT: trust-boundary
    return puts(text);
}

int input_region(int fd) {
    char text[64], copy[16];
    unsigned int n;
    struct buf b;
    struct region r;
    if (recv(fd, &n, sizeof n, 0) != sizeof n)
        return -1;
    buf_init(&b, text, sizeof text);
    buf_add(&b, n);
    buf_region(&b, &r);
    memcpy(copy, r.base, r.length); // EXPECT: trust-boundary
    return copy[0];
}

// Down into a function that others give buffers of their own.
static int last(const struct buf *b, const char *names) { return names[b->used]; }
static int last_of_input(const struct buf *b, const char *names) {
    return names[b->used]; // EXPECT: trust-boundary
}

int ask_both(int fd, const char *names) {
    unsigned char text[64];
    unsigned int n;
    struct buf mine, theirs;
    if (recv(fd, &n, sizeof n, 0) != sizeof n)
        return -1;
    buf_init(&mine, text, sizeof text);
    buf_init(&theirs, text, sizeof text);
    buf_add(&mine, 7);
    buf_add(&theirs, n);
    return last(&mine, names) + last_of_input(&theirs, names);
}

// A copy of the whole structure takes its fields along.
int through_copy(int fd) {
    static int table[8];
    unsigned int n;
    struct buf a, b, c;
    if (recv(fd, &n, sizeof n, 0) != sizeof n)
        return -1;
    buf_init(&a, table, sizeof table);
    buf_init(&c, table, sizeof table);
    buf_add(&a, n);
    b = a;
    memcpy(&a, &c, sizeof a);
    return table[b.used] + // EXPECT: trust-boundary
           table[a.used];
}

// This object is kept, so other functions find it.
struct queue {
    struct buf *first;
};

static void enqueue(struct queue *q, struct buf *b) {
    b->next = q->first;
    q->first = b;
}
static int run(struct queue *q) {
    static int table[8];
    struct buf *b = q->first;
    return table[b->used]; // EXPECT: trust-boundary
}

int serve(struct queue *q, int fd) {
    struct buf b;
    unsigned char text[64];
    unsigned int n;
    if (recv(fd, &n, sizeof n, 0) != sizeof n)
        return -1;
    buf_init(&b, text, sizeof text);
    buf_add(&b, n);
    enqueue(q, &b);
    return run(q);
}
