// A length is read out of the input twice by the same call. A check on the
// first result counts for the second one, unless something changed between.
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>

struct peer {
    struct peer *next;
    unsigned kind, len;
    unsigned char name[16];
};

static unsigned number(const unsigned char *p, int at) {
    return p[at] << 8 | p[at + 1];
}

static unsigned step(unsigned char *p, int at) {
    p[at + 1]++;
    return p[at] << 8 | p[at + 1];
}

#define LEN(p) ((int)number((p), 2))

void checked(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (LEN(in) > 16)
        return;
    to->kind = number(in, 0);
    to->len = LEN(in);
    memcpy(to->name, in + 4, to->len);
}

void checked_in_place(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (number(in, 2) <= sizeof to->name)
        memcpy(to->name, in + 4, number(in, 2));
}

void unchecked(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    to->kind = number(in, 0);
    to->len = LEN(in);
    memcpy(to->name, in + 4, to->len); // EXPECT: trust-boundary
}

void other_argument(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (number(in, 0) > 16)
        return;
    memcpy(to->name, in + 4, number(in, 2)); // EXPECT: trust-boundary
}

void other_buffer(int fd, struct peer *to) {
    unsigned char in[2048], old[2048];
    recv(fd, in, sizeof in, 0);
    recv(fd, old, sizeof old, 0);
    if (number(old, 2) > 16)
        return;
    memcpy(to->name, in + 4, number(in, 2)); // EXPECT: trust-boundary
}

void received_again(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (number(in, 2) > 16)
        return;
    recv(fd, in, sizeof in, 0);
    memcpy(to->name, in + 4, number(in, 2)); // EXPECT: trust-boundary
}

void byte_changed(int fd, struct peer *to, unsigned char *in) {
    recv(fd, in, 2048, 0);
    if (number(in, 2) > 16)
        return;
    in[2] = in[0];
    memcpy(to->name, in + 4, number(in, 2)); // EXPECT: trust-boundary
}

void moved_on(int fd, struct peer *to) {
    unsigned char in[2048], *p = in;
    recv(fd, in, sizeof in, 0);
    if (number(p, 2) > 16)
        return;
    p += 4;
    memcpy(to->name, p + 4, number(p, 2)); // EXPECT: trust-boundary
}

void one_way_only(int fd, struct peer *to, int strict) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (strict && number(in, 2) > 16)
        return;
    memcpy(to->name, in + 4, number(in, 2)); // EXPECT: trust-boundary
}

void not_only_a_reader(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (step(in, 2) > 16)
        return;
    memcpy(to->name, in + 4, step(in, 2)); // EXPECT: trust-boundary
}

void next_round(int fd, struct peer *to) {
    unsigned char in[2048];
    unsigned last = 0;
    for (;;) {
        recv(fd, in, sizeof in, 0);
        memcpy(to->name, in + 4, last); // EXPECT: trust-boundary
        if (number(in, 2) > 16)
            return;
        recv(fd, in, sizeof in, 0);
        last = number(in, 2);
    }
}

// The length is part of the structure that is written to.
void overlapping(int fd, struct peer *to) {
    unsigned char *in = (unsigned char *)to;
    recv(fd, to, sizeof *to, 0);
    if (number(in, 8) > 16)
        return;
    to->kind = to->len;
    memcpy(to->name, in + 20, number(in, 8)); // EXPECT: trust-boundary
}

struct frame {
    int fd;
    unsigned char *data;
    unsigned len;
};

static unsigned length(const struct frame *f) { return f->len; }

static void fill(struct frame *f) {
    recv(f->fd, f->data, 2048, 0);
    f->len = number(f->data, 2);
}

void field_checked(struct frame *f, struct peer *to) {
    fill(f);
    if (length(f) <= 16)
        memcpy(to->name, f->data, length(f));
}

// Numbers in a structure are not bytes, but this function reads such a number.
void field_changed(struct frame *f, struct peer *to) {
    fill(f);
    if (length(f) > 16)
        return;
    f->len = number(f->data, 6);
    memcpy(to->name, f->data, length(f)); // EXPECT: trust-boundary
}

void position_changed(int fd, struct peer *to) {
    unsigned char in[2048];
    int at = 0, *where = &at;
    recv(fd, in, sizeof in, 0);
    if (number(in, at) > 16)
        return;
    *where = 2;
    memcpy(to->name, in + 4, number(in, at)); // EXPECT: trust-boundary
}

static unsigned register_value(const volatile unsigned char *p) {
    return p[0] << 8 | p[1];
}

void changes_by_itself(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (register_value(in) > 16)
        return;
    memcpy(to->name, in + 4, register_value(in)); // EXPECT: trust-boundary
}

// The second read has the bound of the first, but a length of 0 or 1 passes it.
void below_the_header(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (LEN(in) - 2 > 16)
        return;
    to->len = LEN(in) - 2;
    memcpy(to->name, in + 6, to->len); // EXPECT: trust-boundary
}

void above_the_header(int fd, struct peer *to) {
    unsigned char in[2048];
    recv(fd, in, sizeof in, 0);
    if (LEN(in) < 2 || LEN(in) - 2 > 16)
        return;
    to->len = LEN(in) - 2;
    memcpy(to->name, in + 6, to->len);
}
