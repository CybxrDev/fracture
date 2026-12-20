// What a list or a hash table holds says nothing about its other elements,
// unless it really holds bytes from outside.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct node {
    void *data;
    struct node *next;
};
static struct node *all;

static int insert(void *data) {
    struct node *n = malloc(sizeof *n);
    if (!n)
        return -1;
    n->data = data;
    n->next = all;
    all = n;
    return 0;
}

static void *first(void) { return all ? all->data : NULL; }

int add_line(int fd) {
    char *line = malloc(100);
    if (!line || read(fd, line, 100) != 100)
        return -1;
    return insert(line);
}

// The program keeps `top` itself: an object with pointers is not a message.
struct log {
    char *text[16];
    int top;
};

int last_flag(void) {
    static int flags[16];
    struct log *l = first();
    return l ? flags[l->top] : 0;
}

// The same through a field that only ever holds received bytes.
struct packet {
    void *payload;
};
struct header {
    uint32_t kind, size;
};

int receive(struct packet *p, int fd) {
    p->payload = malloc(512);
    if (!p->payload)
        return -1;
    return read(fd, p->payload, 512) == 512 ? 0 : -1;
}

int kind_name(struct packet *p) {
    static int names[16];
    struct header *h = p->payload;
    return names[h->kind]; // EXPECT: trust-boundary
}

// A helper that copies strings passes on what this caller gave it, not what
// others did.
static char *copy(const char *s) {
    size_t n = strlen(s);
    char *out = malloc(n + 1);
    if (!out)
        return NULL;
    for (size_t i = 0; i <= n; i++)
        out[i] = s[i];
    return out;
}

static int table[10];

int from_outside(void) {
    char *home = getenv("LEVEL");
    char *s = home ? copy(home) : NULL;
    return s ? table[atoi(s)] : 0; // EXPECT: trust-boundary
}

int from_inside(void) {
    char *s = copy("7");
    return s ? table[atoi(s)] : 0;
}
