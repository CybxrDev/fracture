// A callee frees an argument only when it fails. Whether its caller goes on
// after a failure decides.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct buffer {
    char *data;
    size_t used, max;
};

/* Frees the whole buffer on failure. */
static int append(struct buffer *b, const char *text, size_t len)
{
    char *bigger;
    if (len > ~b->used) { // EXPECT: lifetime
        free(b->data);
        free(b);
        return 27;
    }
    if (b->used + len > b->max) {
        bigger = realloc(b->data, (b->used + len) * 2);
        if (!bigger) {
            free(b->data);
            free(b);
            return 27;
        }
        b->data = bigger;
        b->max = (b->used + len) * 2;
    }
    memcpy(b->data + b->used, text, len);
    b->used += len;
    return 0;
}

/* ---- the caller frees other things before it looks at the result ---- */

struct login {
    char *user, *proxy, *realm, *nonce, *cnonce, *opaque, *algorithm, *qop;
    char *challenge, *response, *target, *cookie, *referrer, *agent, *range;
    int tries, state, done, picked, wanted, available, more, version;
};

/* Many things to know about, so that fewer ways are kept apart. */
struct stats {
    int sent, received, lost, late, early, twice, shorter, longer, slow, fast;
    int ping, pong, open, closed, full, empty, first, last, high, low;
    int north, south, east, west, up, down, left, right, front, back;
    int red, green, blue, cyan, black, white, thick, thin, round, flat;
    int one, two, three, four, five, six, seven, eight, nine, ten;
    int spring, summer, autumn, winter, dawn, noon, dusk, night, week, year;
};

void show(const struct stats *);

static void clear(struct stats *s)
{
    s->sent = s->received = s->lost = s->late = s->early = 0;
    s->twice = s->shorter = s->longer = s->slow = s->fast = 0;
    s->ping = s->pong = s->open = s->closed = s->full = 0;
    s->empty = s->first = s->last = s->high = s->low = 0;
    s->north = s->south = s->east = s->west = s->up = 0;
    s->down = s->left = s->right = s->front = s->back = 0;
    s->red = s->green = s->blue = s->cyan = s->black = 0;
    s->white = s->thick = s->thin = s->round = s->flat = 0;
    s->one = s->two = s->three = s->four = s->five = 0;
    s->six = s->seven = s->eight = s->nine = s->ten = 0;
    s->spring = s->summer = s->autumn = s->winter = s->dawn = 0;
    s->noon = s->dusk = s->night = s->week = s->year = 0;
}

/* Leaves many different things behind. */
static int log_in(struct login *l, const char *text)
{
    if (l->tries > 3)
        return 0;
    if (l->state == 1) {
        free(l->user);
        l->user = strdup(text);
        free(l->realm);
        l->realm = strdup(text);
        free(l->nonce);
        l->nonce = NULL;
        l->done = 1;
        l->picked = 2;
        l->version = 11;
    } else if (l->state == 2) {
        free(l->proxy);
        l->proxy = strdup(text);
        free(l->cnonce);
        l->cnonce = strdup(text);
        free(l->opaque);
        l->opaque = NULL;
        l->wanted = 1;
        l->more = 0;
        l->tries = 0;
    } else if (l->state == 3) {
        free(l->challenge);
        l->challenge = strdup(text);
        free(l->response);
        l->response = NULL;
        free(l->target);
        l->target = NULL;
        l->available = 0;
        l->done = 0;
    }
    return l->state == 4;
}

int request(struct login *l, struct buffer *b, const char *name)
{
    int result;
    char *host = NULL, *both;
    struct stats s;

    clear(&s);
    if (log_in(l, name))
        return 1;
    both = strdup(name);
    if (!both)
        return 1;
    if (l->version) {
        host = strdup(name);
        if (!host) {
            free(both);
            return 1;
        }
    }
    result = append(b, both, strlen(both));
    if (host)
        free(host);
    free(both);
    if (!result)
        result = append(b, "\r\n", 2);
    show(&s);
    return result;
}

int request_goes_on(struct login *l, struct buffer *b, const char *name)
{
    int result;
    char *host = NULL, *both;
    struct stats s;

    clear(&s);
    if (log_in(l, name))
        return 1;
    both = strdup(name);
    if (!both)
        return 1;
    if (l->version) {
        host = strdup(name);
        if (!host) {
            free(both);
            return 1;
        }
    }
    result = append(b, both, strlen(both));
    if (host)
        free(host);
    free(both);
    if (result)
        result = append(b, "\r\n", 2);
    show(&s);
    return result;
}

/* ---- the callee is called in a loop ---- */

struct line {
    char *text;
    struct line *next;
};

struct options {
    struct line *lines, *more;
    int separate, skip;
};

static int append_lines(struct buffer *b, struct options *o)
{
    struct line *lists[2], *l;
    int i, count = 1;
    char *end;

    lists[0] = o->lines;
    if (o->separate) {
        lists[1] = o->more;
        count++;
    }
    for (i = 0; i < count; i++) {
        l = lists[i];
        while (l) {
            char *cut = NULL;
            end = strchr(l->text, ':');
            if (!end) {
                char *rest;
                end = strchr(l->text, ';');
                if (end) {
                    rest = end;
                    end++;
                    while (*end && *end == ' ')
                        end++;
                    if (*end)
                        end = NULL;
                    else if (*(--end) == ';') {
                        *end = ':';
                        cut = end;
                    }
                    end = rest;
                }
            }
            if (end) {
                end++;
                while (*end && *end == ' ')
                    end++;
                if (*end || cut) {
                    int result = 0;
                    if (o->skip == 1 && strcmp(l->text, "Host:") == 0)
                        ;
                    else if (o->skip == 2 && strcmp(l->text, "Type:") == 0)
                        ;
                    else if (o->skip == 3 && strcmp(l->text, "Length:") == 0)
                        ;
                    else
                        result = append(b, l->text, strlen(l->text));
                    if (cut)
                        *cut = ';';
                    if (result)
                        return result;
                }
            }
            l = l->next;
        }
    }
    return 0;
}

int send_lines(struct options *o)
{
    struct buffer *b = calloc(1, sizeof(*b));
    int result;

    if (!b)
        return 27;
    result = append_lines(b, o);
    if (result)
        return result;
    puts(b->data ? b->data : "");
    free(b->data);
    free(b);
    return 0;
}

int send_lines_anyway(struct options *o)
{
    struct buffer *b = calloc(1, sizeof(*b));

    if (!b)
        return 27;
    append_lines(b, o);
    puts(b->data ? b->data : ""); // EXPECT: lifetime
    return 0;
}

/* ---- the failure is one of many negative numbers ---- */

struct store {
    void *tree;
    char *name;
};

int make_tree(void **tree);

static int to_error(int code)
{
    switch (code) {
    case 1:
        return -64;
    case 2:
        return -67;
    case 3:
        return -68;
    case 4:
        return -69;
    case 5:
        return -70;
    case 6:
        return -71;
    case 7:
        return -72;
    default:
        return -73;
    }
}

static int store_new(struct store **s)
{
    int code;

    *s = calloc(1, sizeof(**s));
    if (!*s)
        return -25;
    code = make_tree(&(*s)->tree);
    if (code != 0) {
        free(*s);
        return to_error(code);
    }
    return 0;
}

static void store_free(struct store *s)
{
    if (!s)
        return;
    if (s->name) // EXPECT: lifetime
        free(s->name);
    free(s);
}

int open_store(void)
{
    struct store *s;
    int r = store_new(&s);

    if (r < 0)
        return r;
    puts(s->name ? s->name : "none");
    store_free(s);
    return 0;
}

int open_store_and_clean_up(void)
{
    struct store *s;
    int r = store_new(&s);

    if (r >= 0)
        puts("open");
    store_free(s);
    return r;
}
