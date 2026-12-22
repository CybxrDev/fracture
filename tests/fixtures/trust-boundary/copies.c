// A copy is not another name for the original, and memory that is given back
// is not a message to its next user.
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static int levels[8];

struct link {
    int fd;
    char kept[64];
    const char *pending;
    char *shared;
};

// Writing to the copy leaves the original alone.
int reuse(int fd, struct link *l) {
    char text[64];
    memcpy(text, l->kept, sizeof text);
    if (recv(fd, text, sizeof text, 0) != sizeof text)
        return -1;
    return text[0];
}
int kept_level(struct link *l) {
    return levels[(unsigned char)l->kept[0]];
}

struct slot {
    char *text;
};
int fill(int fd, struct slot *s) {
    char *text = s->text;
    return recv(fd, text, 64, 0) == 64 ? 0 : -1;
}
int slot_level(struct slot *s) {
    return levels[(unsigned char)s->text[0]]; // EXPECT: trust-boundary
}

// What is only sent does not change, whoever else keeps a pointer to it.
static int queue(struct link *l, const char *data) {
    l->pending = data;
    return write(l->fd, l->pending, 4);
}
int refill(struct link *l) { return recv(l->fd, (char *)l->pending, 4, 0); }

int greet(struct link *l) {
    char text[4] = {1, 0, 0, 0};
    if (queue(l, text) != 4)
        return -1;
    return levels[(unsigned char)text[0]];
}

static int lend(struct link *l, char *data) {
    l->shared = data;
    return recv(l->fd, l->shared, 4, 0);
}
int borrow(struct link *l) {
    char text[4];
    if (lend(l, text) != 4)
        return -1;
    return levels[(unsigned char)text[0]]; // EXPECT: trust-boundary
}

// An allocator with free lists.
struct element {
    struct element *next;
};
struct pool {
    struct element *free[16];
};

static void *pool_get(struct pool *p, size_t n) {
    struct element *e = p->free[n / 16];
    if (e)
        p->free[n / 16] = e->next;
    return e;
}
static void pool_put(struct pool *p, void *mem, size_t n) {
    struct element *e = mem;
    e->next = p->free[n / 16];
    p->free[n / 16] = e;
}

struct entry {
    unsigned int kind, size;
};

int read_entry(struct pool *p, int fd) {
    struct entry *e = pool_get(p, sizeof *e);
    if (!e || recv(fd, e, sizeof *e, 0) != sizeof *e)
        return -1;
    pool_put(p, e, sizeof *e);
    return 0;
}

int entry_name(struct pool *p, const int *names) {
    struct entry *e = pool_get(p, sizeof *e);
    return e ? names[e->kind] : 0;
}

int entry_name_read(struct pool *p, const int *names, int fd) {
    struct entry *e = pool_get(p, sizeof *e);
    if (!e || recv(fd, e, sizeof *e, 0) != sizeof *e)
        return -1;
    return names[e->kind]; // EXPECT: trust-boundary
}
