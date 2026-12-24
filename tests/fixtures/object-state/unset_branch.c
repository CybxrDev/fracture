/* One field of several is not set on some path, and read by other code. */
#include <stdlib.h>
#include <string.h>

/* a: set in one branch only */
struct conn {
    int fd;
    int timeout;
    char *peer;
};
static struct conn *current;

int conn_open(int fd, int slow)
{
    struct conn *c = malloc(sizeof(struct conn));
    if (c == NULL)
        return -1;
    c->fd = fd;
    c->peer = NULL;
    if (slow)
        c->timeout = 60;
    current = c;
    return 0;
}

int conn_wait(void)
{
    return current->fd + current->timeout; // EXPECT: object-state
}

/* a, set in both */
struct conn2 {
    int fd;
    int timeout;
};
static struct conn2 *current2;

int conn2_open(int fd, int slow)
{
    struct conn2 *c = malloc(sizeof(struct conn2));
    if (c == NULL)
        return -1;
    c->fd = fd;
    if (slow)
        c->timeout = 60;
    else
        c->timeout = 5;
    current2 = c;
    return 0;
}

int conn2_wait(void)
{
    return current2->fd + current2->timeout;
}

/* b: clean-up after a failure looks at what was not reached */
struct job {
    char *name;
    char *args;
};

void job_free(struct job *j)
{
    if (j == NULL)
        return;
    free(j->name);
    free(j->args); // EXPECT: object-state
    free(j);
}

struct job *job_new(const char *name, const char *args)
{
    struct job *j = malloc(sizeof *j);
    if (j == NULL)
        return NULL;
    j->name = strdup(name);
    if (j->name == NULL) {
        job_free(j);
        return NULL;
    }
    j->args = strdup(args);
    return j;
}

/* b, reached with everything set */
struct task {
    char *name;
    char *args;
};

void task_free(struct task *j)
{
    if (j == NULL)
        return;
    free(j->name);
    free(j->args);
    free(j);
}

struct task *task_new(const char *name, const char *args)
{
    int ret = -1;
    struct task *j = malloc(sizeof *j);
    if (j == NULL)
        return NULL;
    j->args = NULL;
    j->name = strdup(name);
    if (j->name == NULL)
        goto out;
    j->args = strdup(args);
    ret = 0;
out:
    if (ret != 0) {
        task_free(j);
        j = NULL;
    }
    return j;
}

/* c: only the paths that failed leave it out, and they free the object */
struct item {
    int kind;
    int size;
};
static struct item *items[8];

int item_add(int i, int kind)
{
    int ret = -1;
    struct item *it = malloc(sizeof *it);
    if (it == NULL)
        return -1;
    it->kind = kind;
    if (kind < 0)
        goto out;
    it->size = kind * 2;
    items[i & 7] = it;
    ret = 0;
out:
    if (ret != 0)
        free(it);
    return ret;
}

int item_size(int i)
{
    return items[i & 7]->size;
}

/* d: stored first, but the result says that it is not ready */
struct dev {
    int id;
    int speed;
};

int probe(int id);

int dev_open(struct dev **out, int id)
{
    struct dev *d = malloc(sizeof *d);
    if (d == NULL)
        return -1;
    *out = d;
    d->id = id;
    if (probe(id) == 0)
        return -1;
    d->speed = 9600;
    return 0;
}

int dev_speed(int id)
{
    struct dev *d;
    if (dev_open(&d, id) != 0)
        return 0;
    return d->speed;
}

/* e: a function that makes objects, and callers that forget a field */
struct msg {
    int type;
    int len;
    struct msg *link;
};
struct box {
    struct msg *in;
};

struct msg *msg_new(int type)
{
    struct msg *m = malloc(sizeof *m);
    if (m == NULL)
        return NULL;
    m->type = type;
    m->link = NULL;
    return m;
}

int box_put(struct box *b)
{
    struct msg *m = msg_new(1);
    if (m == NULL)
        return -1;
    b->in = m;
    return 0;
}

int box_len(struct box *b)
{
    return b->in ? b->in->len : 0; // EXPECT: object-state
}

/* e, with a caller that does not */
struct note {
    int type;
    int len;
};
struct pad {
    struct note *in;
};

struct note *note_new(int type)
{
    struct note *m = malloc(sizeof *m);
    if (m == NULL)
        return NULL;
    m->type = type;
    return m;
}

int pad_put(struct pad *b, int len)
{
    struct note *m = note_new(1);
    if (m == NULL)
        return -1;
    b->in = m;
    m->len = len;
    return 0;
}

int pad_len(struct pad *b)
{
    return b->in ? b->in->len : 0;
}

/* f: an existing one is changed, or a new one made */
struct rule {
    int id;
    int min;
    int flags;
};
static struct rule *the_rule;

int rule_set(int id, int min)
{
    struct rule *r = the_rule;
    int fresh = 0;
    if (r == NULL) {
        r = malloc(sizeof *r);
        if (r == NULL)
            return 0;
        r->id = id;
        fresh = 1;
    }
    if (min != -1)
        r->min = min;
    r->flags = 0;
    if (fresh)
        the_rule = r;
    return 1;
}

int rule_ok(int n)
{
    return the_rule && n >= the_rule->min + the_rule->flags; // EXPECT: object-state
}

/* g: many ways to fail, before and after the field is set */
struct coder {
    int state;
    int timeout;
};
struct stream {
    struct coder *coder;
};

int prepare(int n);

int coder_init(struct stream *s, int timeout)
{
    int ret;
    struct coder *c = malloc(sizeof *c);
    if (c == NULL)
        return 5;
    s->coder = c;
    c->state = 0;
    ret = prepare(1);
    if (ret != 0)
        return ret;
    c->timeout = timeout;
    ret = prepare(2);
    if (ret != 0)
        return ret;
    if (prepare(3))
        return 5;
    return 0;
}

int coder_wait(struct stream *s)
{
    return s->coder->timeout;
}
