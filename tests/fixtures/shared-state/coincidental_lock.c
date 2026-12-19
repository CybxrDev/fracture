/* A general-purpose buffer that is mostly used while some unrelated lock is held.
 * That callers hold a lock does not mean it protects what their helpers touch. */
#include <pthread.h>

struct buffer {
    char *base;
    int used;
};

struct zone {
    pthread_mutex_t lock;
    int serial;
};

void buffer_put(struct buffer *b, char c)
{
    b->base[b->used++] = c;
}

void buffer_clear(struct buffer *b)
{
    b->used = 0;
}

int buffer_used(struct buffer *b)
{
    return b->used;
}

void zone_write(struct zone *z, struct buffer *b)
{
    pthread_mutex_lock(&z->lock);
    buffer_clear(b);
    buffer_put(b, (char)z->serial);
    pthread_mutex_unlock(&z->lock);
}

int zone_bump(struct zone *z, struct buffer *b)
{
    int n;
    pthread_mutex_lock(&z->lock);
    z->serial++;
    buffer_put(b, 'b');
    n = buffer_used(b);
    pthread_mutex_unlock(&z->lock);
    return n;
}

void zone_reset(struct zone *z, struct buffer *b)
{
    pthread_mutex_lock(&z->lock);
    z->serial = 0;
    buffer_clear(b);
    pthread_mutex_unlock(&z->lock);
}

void log_line(struct buffer *b)
{
    buffer_put(b, '\n');
}
