/* What a callee does to an output argument depends on its result. */
#include <stdlib.h>
#include <string.h>

struct item {
    struct item *next;
    int kind;
};

int check(const char *in, int part);

/* Fails without touching the argument, or after freeing what it put there. */
int lookup(const char *in, int kind, struct item **out)
{
    if (kind < 0)
        return 5;
    if (kind == 0) {
        *out = malloc(sizeof(**out));
        if (*out == NULL)
            return 4;
        return 0;
    }
    *out = malloc(sizeof(**out));
    if (*out == NULL)
        return 4;
    if (check(in, kind) != 0) {
        free(*out);
        return 4;
    }
    return 0;
}

/* The argument is only stale after a failure. */
int retry(const char *in, int n)
{
    struct item *it;
    int kind, sum = 0;
    for (kind = 0; kind < n; kind++) {
        if (lookup(in, kind, &it) != 0)
            return -1;
        sum += it->kind;
        free(it);
    }
    return sum;
}

int ignore_failure(const char *in, int n)
{
    struct item *it = NULL;
    if (lookup(in, n, &it) != 0)
        check(in, 1);
    free(it); // EXPECT: lifetime
    return 0;
}

/* An optional output argument that is cleared first. */
static int load(const char *in, char **commentp)
{
    if (commentp != NULL)
        *commentp = NULL;
    if (check(in, 0) != 0)
        return -1;
    if (commentp != NULL)
        *commentp = strdup(in);
    return 0;
}

int load_twice(const char *in)
{
    char *comment = NULL;
    load(in, &comment);
    if (comment == NULL || comment[0] == 0) {
        free(comment);
        load(in, &comment);
    }
    free(comment);
    return 0;
}

/* Here a failure leaves the old value. */
static int load_late(const char *in, char **commentp)
{
    if (check(in, 0) != 0)
        return -1;
    if (commentp != NULL)
        *commentp = strdup(in);
    return 0;
}

int load_late_twice(const char *in)
{
    char *comment = NULL;
    load_late(in, &comment);
    if (comment == NULL || comment[0] == 0) {
        free(comment);
        load_late(in, &comment);
    }
    free(comment); // EXPECT: lifetime
    return 0;
}

/* Three results: 1 without touching the argument, -1 after clearing it. */
static int parse_scheme(const char *in, char **userp)
{
    if (strncmp(in, "scheme:", 7) != 0)
        return 1;
    *userp = NULL;
    if (in[7] == 0)
        return -1;
    *userp = strdup(in + 7);
    return 0;
}

int each_scheme(char **in, int n)
{
    char *user = NULL;
    int i, r, bad = 0;
    for (i = 0; i < n; i++) {
        free(user);
        r = parse_scheme(in[i], &user);
        if (r == -1) {
            bad++;
            continue;
        }
        if (r != 0)
            user = strdup(in[i]);
    }
    free(user);
    return bad;
}

int each_scheme_badly(char **in, int n)
{
    char *user = NULL;
    int i, r, bad = 0;
    for (i = 0; i < n; i++) {
        free(user); // EXPECT: lifetime
        r = parse_scheme(in[i], &user);
        if (r == 1) {
            bad++;
            continue;
        }
    }
    free(user);
    return bad;
}

/* A list built in a loop: what the argument ends up holding is not known, but
 * it is not what was there before. */
static int query(const char *in, struct item **out)
{
    struct item *cur, *prev = NULL;
    int i;
    if (in[0] == 0)
        return 5;
    *out = NULL;
    for (i = 0; in[i]; i++) {
        if ((cur = calloc(1, sizeof(*cur))) == NULL)
            return 6;
        if (prev)
            prev->next = cur;
        else
            *out = cur;
        prev = cur;
    }
    return 0;
}

static void item_free(struct item *it)
{
    struct item *next;
    for (; it != NULL; it = next) {
        next = it->next;
        free(it);
    }
}

int poll_twice(const char *in, int tries)
{
    struct item *all, *it;
    int i, n = 0;
    for (i = 0; i < tries; i++) {
        if (query(in, &all) != 0)
            return -1;
        for (it = all; it; it = it->next)
            n += it->kind;
        item_free(all);
    }
    return n;
}

int poll_once(const char *in, int tries)
{
    struct item *all, *it;
    int i, n = 0;
    if (query(in, &all) != 0)
        return -1;
    for (i = 0; i < tries; i++) {
        for (it = all; it; it = it->next) // EXPECT: lifetime
            n += it->kind;
        item_free(all);
    }
    return n;
}

/* The result of each step is tested, then success hands the object over. */
int step_one(const char *in);
int step_two(const char *in);
int step_three(const char *in);

static int build_steps(const char *in, struct item **out)
{
    struct item *it;
    int r;
    *out = NULL;
    if ((it = calloc(1, sizeof(*it))) == NULL)
        return -2;
    if ((r = step_one(in)) != 0)
        goto done;
    if ((r = step_two(in)) != 0)
        goto done;
    if ((r = step_three(in)) != 0)
        goto done;
    if (in[0] == 'x') {
        r = -4;
        goto done;
    }
    *out = it;
    r = 0;
done:
    if (r != 0)
        free(it);
    return r;
}

static int build_steps_early(const char *in, struct item **out)
{
    struct item *it;
    int r;
    *out = NULL;
    if ((it = calloc(1, sizeof(*it))) == NULL)
        return -2;
    if ((r = step_one(in)) != 0)
        goto done;
    *out = it;
    if ((r = step_two(in)) != 0)
        goto done;
    r = 0;
done:
    if (r != 0)
        free(it);
    return r;
}

int use_steps(const char *in)
{
    struct item *it;
    int kind = 0;
    build_steps(in, &it);
    if (it != NULL)
        kind = it->kind;
    free(it);
    return kind;
}

int use_steps_early(const char *in)
{
    struct item *it;
    int kind = 0;
    build_steps_early(in, &it);
    if (it != NULL)
        kind = it->kind; // EXPECT: lifetime
    return kind;
}

/* The kind starts as zero and is then read from the input: callers must not
 * believe that it is still zero. */
static void get_kind(const char *in, int *kind)
{
    *kind = in[0];
}

static int next_kind(const char *in, int *kind)
{
    *kind = 0;
    if (in == NULL)
        return -1;
    get_kind(in, kind);
    return 0;
}

int use_if_kind(const char *in, struct item *it)
{
    int kind;
    if (next_kind(in, &kind) != 0)
        return -1;
    free(it);
    if (kind != 0)
        return it->kind; // EXPECT: lifetime
    return 0;
}

int use_if_no_kind(const char *in, struct item *it)
{
    int kind;
    if (next_kind(in, &kind) != 0) {
        free(it);
        if (kind != 0)
            return it->kind;
        return -1;
    }
    return 0;
}

/* Two results other than zero, of which only one leaves the arguments alone,
 * and a second parser for that one. */
static int parse_uri(const char *in, char **user, char **host)
{
    char *u, *h;
    if (in[0] != 's')
        return 1;
    *user = NULL;
    *host = NULL;
    if ((u = strdup(in)) == NULL)
        return -1;
    if ((h = strdup(in + 1)) == NULL) {
        free(u);
        return -1;
    }
    *user = u;
    *host = h;
    return 0;
}

static void parse_plain(const char *in, char **user, char **host)
{
    *user = NULL;
    *host = strdup(in);
}

int parse_all(char **in, int n)
{
    char *user = NULL, *host = NULL;
    int i, r, errs = 0;
    for (i = 0; i < n; i++) {
        free(user);
        free(host);
        r = parse_uri(in[i], &user, &host);
        if (r == -1) {
            errs++;
            continue;
        }
        if (r != 0)
            parse_plain(in[i], &user, &host);
    }
    free(user);
    free(host);
    return errs;
}

int parse_all_uris(char **in, int n)
{
    char *user = NULL, *host = NULL;
    int i, r, errs = 0;
    for (i = 0; i < n; i++) {
        free(user); // EXPECT: lifetime
        free(host); // EXPECT: lifetime
        r = parse_uri(in[i], &user, &host);
        if (r != 0) {
            errs++;
            continue;
        }
    }
    free(user);
    free(host);
    return errs;
}
