// The further a value travels from object to object, the less certain it is
// that this one was meant.
#include <stdint.h>
#include <sys/socket.h>

struct hello { uint32_t kind; };
struct a { uint32_t x; };
struct b { uint32_t x; };
struct c { uint32_t x; };
struct d { uint32_t x; };

static int names[8];

int near(int fd) {
    struct hello h;
    if (recv(fd, &h, sizeof h, 0) != sizeof h)
        return -1;
    return names[h.kind]; // EXPECT: trust-boundary
}

int start(int fd, struct a *a) {
    struct hello h;
    if (recv(fd, &h, sizeof h, 0) != sizeof h)
        return -1;
    a->x = h.kind;
    return 0;
}
void second(struct a *a, struct b *b) { b->x = a->x; }
void third(struct b *b, struct c *c) { c->x = b->x; }
void fourth(struct c *c, struct d *d) { d->x = c->x; }

int far(struct d *d) {
    return names[d->x]; // EXPECT: trust-boundary
}
