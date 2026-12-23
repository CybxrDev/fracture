/* Locals that start as NULL and are set on some of the ways to their use. */
#include <stddef.h>
#include <sys/uio.h>

struct buf {
    char *pos, *last;
    unsigned in_file : 1;
};

struct chain {
    struct buf *buf;
    struct chain *next;
};

/* Joins neighbours. If the first buffer has no memory, `last` equals it. */
int join(struct iovec *vec, struct chain *c)
{
    struct iovec *iov = NULL;
    char *last = NULL;
    int n = 0;

    for (; c; c = c->next) {
        size_t size = (size_t)(c->buf->last - c->buf->pos);
        if (last == c->buf->pos) {
            iov->iov_len += size; // EXPECT: nullness
        } else {
            iov = &vec[n++];
            iov->iov_base = c->buf->pos;
            iov->iov_len = size;
        }
        last = c->buf->pos + size;
    }
    return n;
}

/* Leaves out buffers without memory first. */
int join_memory(struct iovec *vec, struct chain *c)
{
    struct iovec *iov = NULL;
    char *last = NULL;
    int n = 0;

    for (; c; c = c->next) {
        size_t size;
        if (c->buf->in_file)
            continue;
        size = (size_t)(c->buf->last - c->buf->pos);
        if (last == c->buf->pos) {
            iov->iov_len += size; // EXPECT: nullness
        } else {
            iov = &vec[n++];
            iov->iov_base = c->buf->pos;
            iov->iov_len = size;
        }
        last = c->buf->pos + size;
    }
    return n;
}

/* Asks the pointer itself. */
int join_checked(struct iovec *vec, struct chain *c)
{
    struct iovec *iov = NULL;
    char *last = NULL;
    int n = 0;

    for (; c; c = c->next) {
        size_t size = (size_t)(c->buf->last - c->buf->pos);
        if (iov != NULL && last == c->buf->pos) {
            iov->iov_len += size;
        } else {
            iov = &vec[n++];
            iov->iov_base = c->buf->pos;
            iov->iov_len = size;
        }
        last = c->buf->pos + size;
    }
    return n;
}

/* Something else says whether it was set: weak. */
size_t length_of(struct iovec *vec, const struct buf *b)
{
    struct iovec *iov = NULL;
    if (b->in_file)
        iov = vec;
    return iov->iov_len; // EXPECT: nullness
}
