// Input cut into blocks: what remains is smaller than a block.
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>

struct hash {
    uint32_t state[4];
    unsigned char data[64];
    unsigned int num;
};

static void block(struct hash *c, const unsigned char *p, size_t n) {
    while (n--)
        for (int i = 0; i < 64; i++)
            c->state[i % 4] += *p++;
}

static void update(struct hash *c, const unsigned char *data, size_t len) {
    unsigned char *p = c->data;
    size_t n = len / 64;
    if (n > 0) {
        block(c, data, n);
        n *= 64;
        data += n;
        len -= n;
    }
    if (len != 0) {
        c->num = (unsigned int)len;
        memcpy(p, data, len);
    }
}

// Whole blocks are taken away here as well, but of another size.
static void update_wrong(struct hash *c, const unsigned char *data, size_t len) {
    unsigned char *p = c->data;
    size_t n = len / 64;
    if (n > 0) {
        block(c, data, n);
        n *= 32;
        data += n;
        len -= n;
    }
    if (len != 0)
        memcpy(p, data, len); // EXPECT: trust-boundary
}

struct message {
    unsigned char *data;
    unsigned int length;
};

int receive(struct message *m, int fd) {
    if (recv(fd, m->data, 4096, 0) < 2)
        return -1;
    m->length = m->data[0] << 8 | m->data[1];
    return 0;
}

int digest(struct message *m, struct hash *a, struct hash *b) {
    unsigned char *data = m->data;
    size_t len = m->length;
    update(a, data, len);
    update_wrong(b, data, len);
    return 0;
}
