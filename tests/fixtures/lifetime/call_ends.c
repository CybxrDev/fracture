// The result of a call is tested right after it, while the ways that led there
// differ in what was freed before, which has nothing to do with it.
#include <stdlib.h>
#include <string.h>

struct transport {
    char *packet, *buffer, *header, *trailer, *banner;
    char *in_key, *out_key, *next_key, *in_mac, *out_mac;
    int busy;
};

struct addr {
    struct addr *next;
    int family;
};

/* Many things to know about, so that fewer ways are kept apart. */
struct stats {
    int sent, received, lost, late, early, twice, shorter, longer, slow, fast;
    int ping, pong, open, closed, full, empty, first, last, high, low;
    int north, south, east, west, up, down, left, right, front, back;
};

int send_now(struct transport *);
void show(const struct stats *);

static void clear(struct stats *s)
{
    s->sent = s->received = s->lost = s->late = s->early = 0;
    s->twice = s->shorter = s->longer = s->slow = s->fast = 0;
    s->ping = s->pong = s->open = s->closed = s->full = 0;
    s->empty = s->first = s->last = s->high = s->low = 0;
    s->north = s->south = s->east = s->west = s->up = 0;
    s->down = s->left = s->right = s->front = s->back = 0;
}

static void notify(struct transport *t, const char *text)
{
    if (t->busy) {
        free(t->packet);
        free(t->buffer);
        free(t->header);
        free(t->trailer);
        free(t->banner);
        t->packet = strdup(text);
        t->buffer = t->header = t->trailer = t->banner = NULL;
        return;
    }
    if (send_now(t) == 0) {
        free(t->in_key);
        free(t->out_key);
        free(t->next_key);
        free(t->in_mac);
        free(t->out_mac);
        t->in_key = strdup(text);
        t->out_key = t->next_key = t->in_mac = t->out_mac = NULL;
    }
}

static const char *pick(struct transport *t, const char *host, int *any)
{
    *any = 0;
    if (host == NULL)
        return NULL;
    if (strcmp(host, "*") == 0) {
        *any = 1;
        notify(t, "all addresses");
        return NULL;
    }
    return host;
}

static void free_all(struct addr *a)
{
    struct addr *next;
    for (; a != NULL; a = next) {
        next = a->next;
        free(a);
    }
}

/* Leaves a freed list behind if memory runs out half way. */
static int resolve(const char *host, int family, struct addr **res)
{
    struct addr *cur, *prev = NULL;
    int i;

    if (family != 2)
        return 5;
    if (host == NULL) {
        *res = calloc(1, sizeof(**res));
        if (*res == NULL)
            return 6;
        return 0;
    }
    if (host[0] == 0)
        return 8;
    *res = NULL;
    for (i = 0; host[i]; i++) {
        cur = calloc(1, sizeof(*cur));
        if (cur == NULL) {
            if (*res != NULL)
                free_all(*res);
            return 6;
        }
        if (prev)
            prev->next = cur;
        else
            *res = cur;
        prev = cur;
    }
    return 0;
}

int listen_on(struct transport *t, const char *host, int family)
{
    struct addr *a, *all;
    struct stats s;
    int r, any;

    clear(&s);
    host = pick(t, host, &any);
    if ((r = resolve(host, family, &all)) != 0) {
        notify(t, "failed");
        return 0;
    }
    for (a = all; a; a = a->next)
        s.sent += a->family;
    free_all(all);
    show(&s);
    return any;
}

int listen_on_badly(struct transport *t, const char *host, int family)
{
    struct addr *a, *all = NULL;
    struct stats s;
    int r, any;

    clear(&s);
    host = pick(t, host, &any);
    if ((r = resolve(host, family, &all)) == 5) {
        notify(t, "failed");
        return 0;
    }
    for (a = all; a; a = a->next) // EXPECT: lifetime
        s.sent += a->family;
    free_all(all);
    show(&s);
    return any;
}
