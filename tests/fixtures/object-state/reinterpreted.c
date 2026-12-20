/* One function for many requests: what its last argument points to depends on
   the request. */
#include <unistd.h>

struct chan { int kind; int fd; char *text; };
struct hooks { int (*start)(void); int (*stop)(void); };
enum { TEXT, COPY, HOOKS };

int control(struct chan *c, int request, void *arg)
{
    struct chan *other;
    switch (request) {
    case TEXT:
        *(char **)arg = c->text;
        return 0;
    case HOOKS:
        ((struct hooks *)arg)->start = 0;
        return 0;
    case COPY:
        other = arg;
        return write(other->fd, c->text, 1); // EXPECT: object-state
    }
    return -1;
}

int text(struct chan *c)
{
    char *t;
    control(c, TEXT, &t);
    return t[0];
}

int hooks(struct chan *c)
{
    struct hooks h;
    control(c, HOOKS, &h);
    return h.start != 0;
}

int copy_to_nowhere(struct chan *c)
{
    struct chan other;
    return control(c, COPY, &other);
}
