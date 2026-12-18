// What counts as a sufficient bound. All lengths come from the network.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>

struct config {
    size_t max_users;
};
struct buf {
    char *data;
    size_t cap;
};
struct hdr {
    uint32_t len;
    int32_t slen;
    uint16_t small;
    uint32_t off;
};

static int get(int fd, struct hdr *h) { return recv(fd, h, sizeof *h, 0) == sizeof *h ? 0 : -1; }

int unchecked(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    memcpy(dst, src, h.len); // EXPECT: trust-boundary
    return dst[0];
}

int against_the_destination(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.len > sizeof dst)
        return -1;
    memcpy(dst, src, h.len);
    return dst[0];
}

int clamped(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    size_t n = h.len < sizeof dst ? h.len : sizeof dst;
    memcpy(dst, src, n);
    return dst[0];
}

int against_something_else(int fd, struct config *cfg, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.len > cfg->max_users)
        return -1;
    memcpy(dst, src, h.len); // EXPECT: trust-boundary
    return dst[0];
}

int against_too_much(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.len > 1024)
        return -1;
    memcpy(dst, src, h.len); // EXPECT: trust-boundary
    return dst[0];
}

int can_wrap(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.len + 16 > sizeof dst)
        return -1;
    memcpy(dst + 16, src, h.len); // EXPECT: trust-boundary
    return dst[0];
}

int cannot_wrap(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if ((size_t)h.len + 16 > sizeof dst)
        return -1;
    memcpy(dst + 16, src, h.len);
    return dst[0];
}

int two_lengths(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    uint32_t end;
    if (get(fd, &h))
        return -1;
    end = h.off + h.len;
    if (end > sizeof dst)
        return -1;
    memcpy(dst + h.off, src, h.len); // EXPECT: trust-boundary
    return dst[0];
}

int only_the_upper_side(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.slen > 128)
        return -1;
    memcpy(dst, src, h.slen); // EXPECT: trust-boundary
    return dst[0];
}

int both_sides(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.slen < 0 || h.slen > 128)
        return -1;
    memcpy(dst, src, h.slen);
    return dst[0];
}

int allocation_wraps(int fd, const char *src) {
    struct hdr h;
    char *dst;
    if (get(fd, &h))
        return -1;
    dst = malloc(h.len * 16u); // EXPECT: trust-boundary
    if (!dst)
        return -1;
    dst[0] = 0;
    free(dst);
    return 0;
}

int small_allocation(int fd) {
    struct hdr h;
    char *dst;
    if (get(fd, &h))
        return -1;
    dst = malloc(h.small * 16u);
    if (!dst)
        return -1;
    free(dst);
    return 0;
}

int into_a_capacity(int fd, struct buf *b, const char *src) {
    struct hdr h;
    if (get(fd, &h))
        return -1;
    if (h.len > b->cap)
        return -1;
    memcpy(b->data, src, h.len);
    return 0;
}

static int reserve(struct buf *b, size_t n) {
    char *p;
    if (n <= b->cap)
        return 0;
    p = realloc(b->data, n);
    if (!p)
        return -1;
    b->data = p;
    b->cap = n;
    return 0;
}

// The callee made room: weak, but the source side is still unknown.
int reserved(int fd, struct buf *b, const char *src) {
    struct hdr h;
    if (get(fd, &h))
        return -1;
    if (reserve(b, h.small))
        return -1;
    memcpy(b->data, src, h.small); // EXPECT: trust-boundary
    return 0;
}

static void copy_in(char *to, const char *from, size_t n) {
    memcpy(to, from, n); // EXPECT: trust-boundary
}

int through_a_wrapper(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    copy_in(dst, src, h.len);
    return dst[0];
}

static void copy_ok(char *to, const char *from, size_t n) { memcpy(to, from, n); }

int through_a_wrapper_checked(int fd, const char *src) {
    struct hdr h;
    char dst[128];
    if (get(fd, &h))
        return -1;
    if (h.len > sizeof dst)
        return -1;
    copy_ok(dst, src, h.len);
    return dst[0];
}
