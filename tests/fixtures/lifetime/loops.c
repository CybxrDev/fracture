// Loops that take many rounds to understand, and pointers that every round
// frees first and then sets again.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int start(const char *user, const char *host, int port, const char *path);
void report(const char *, const char *);

static int errors;
static const char *options[4];

/* Leaves the arguments alone if it is not a URI at all. */
static int parse_uri(const char *in, char **userp, char **hostp, int *portp, char **pathp)
{
    char *copy, *user = NULL, *host = NULL, *path = NULL;
    int port = -1, ret = -1;

    if (strncmp(in, "scp://", 6) != 0)
        return 1;
    if (userp != NULL)
        *userp = NULL;
    if (hostp != NULL)
        *hostp = NULL;
    if (portp != NULL)
        *portp = -1;
    if (pathp != NULL)
        *pathp = NULL;
    copy = strdup(in + 6);
    if (copy == NULL)
        return -1;
    if (strchr(copy, '@') != NULL && (user = strdup(copy)) == NULL)
        goto out;
    if ((host = strdup(copy)) == NULL)
        goto out;
    if (strchr(copy, ':') != NULL && (port = atoi(copy)) <= 0)
        goto out;
    if (strchr(copy, '/') != NULL && (path = strdup(copy)) == NULL)
        goto out;
    if (userp != NULL) {
        *userp = user;
        user = NULL;
    }
    if (hostp != NULL) {
        *hostp = host;
        host = NULL;
    }
    if (portp != NULL)
        *portp = port;
    if (pathp != NULL) {
        *pathp = path;
        path = NULL;
    }
    ret = 0;
out:
    free(copy);
    free(user);
    free(host);
    free(path);
    return ret;
}

static int parse_plain(const char *in, char **userp, char **hostp, char **pathp)
{
    char *colon;

    *userp = NULL;
    *hostp = NULL;
    *pathp = NULL;
    if ((colon = strchr(in, ':')) == NULL)
        return -1;
    *userp = strdup(in);
    *hostp = strdup(in);
    *pathp = strdup(colon);
    return 0;
}

void copy_all(int argc, char **argv)
{
    const char *a = NULL, *b = NULL, *c = NULL, *d = NULL, *e = NULL;
    const char *f = NULL, *g = NULL, *h = NULL, *k = NULL;
    char *user = NULL, *host = NULL, *path = NULL;
    int i, j, r, port = -1;

    for (i = 0; i < argc - 1; i++) {
        free(user);
        free(host);
        free(path);
        r = parse_uri(argv[i], &user, &host, &port, &path);
        if (r == -1) {
            ++errors;
            continue;
        }
        if (r != 0)
            parse_plain(argv[i], &user, &host, &path);
        if (user != NULL && strlen(user) > 10) {
            ++errors;
            continue;
        }
        for (j = 0; j < 4; j++)
            if (options[j] != NULL)
                report(options[j], argv[i]);
        /* The last ones, for the message below. */
        k = h;
        h = g;
        g = f;
        f = e;
        e = d;
        d = c;
        c = b;
        b = a;
        a = argv[i];
        if (start(user, host, port, path) < 0)
            errors = 1;
    }
    if (errors)
        report(a, k);
    free(user);
    free(host);
    free(path);
}

/* The same without the second parser. */
void copy_all_uris(int argc, char **argv)
{
    const char *a = NULL, *b = NULL, *c = NULL, *d = NULL, *e = NULL;
    const char *f = NULL, *g = NULL, *h = NULL, *k = NULL;
    char *user = NULL, *host = NULL, *path = NULL;
    int i, j, r, port = -1;

    for (i = 0; i < argc - 1; i++) {
        free(user); // EXPECT: lifetime
        free(host); // EXPECT: lifetime
        free(path); // EXPECT: lifetime
        r = parse_uri(argv[i], &user, &host, &port, &path);
        if (r == -1) {
            ++errors;
            continue;
        }
        if (user != NULL && strlen(user) > 10) {
            ++errors;
            continue;
        }
        for (j = 0; j < 4; j++)
            if (options[j] != NULL)
                report(options[j], argv[i]);
        /* The last ones, for the message below. */
        k = h;
        h = g;
        g = f;
        f = e;
        e = d;
        d = c;
        c = b;
        b = a;
        a = argv[i];
        if (start(user, host, port, path) < 0)
            errors = 1;
    }
    if (errors)
        report(a, k);
    free(user);
    free(host);
    free(path);
}

/* ---- the first element of a list, under another name ---- */

struct entry {
    struct entry *next;
    int family;
};

int get(const char *name, struct entry **out);
int open_one(int family);
int use_one(int s, struct entry *e);

/* Frees what it is given, but not if it fails early. */
static int try_entry(int s, struct entry *e)
{
    int r;

    if (s > 100)
        return -1;
    r = use_one(s, e);
    free(e);
    return r;
}

int reach(const char *name, const char *from, int wait)
{
    struct entry *all, *e;
    int s = -1;

    if (get(name, &all) != 0)
        return -1;
    for (e = all; e != NULL; e = e->next) {
        s = open_one(e->family);
        if (s < 0)
            continue;
        if (from) {
            struct entry *own, *o;
            if (get(from, &own) != 0) {
                free(all);
                return -1;
            }
            for (o = own; o != NULL; o = o->next)
                if (use_one(s, o) == 0)
                    break;
            free(own);
            if (o == NULL)
                continue;
        }
        if (wait) {
            int r = try_entry(s, e);
            free(all); // EXPECT: lifetime
            return r;
        }
        if (use_one(s, e) == 0)
            break;
    }
    free(all);
    return s;
}

int reach_safely(const char *name, const char *from, int wait)
{
    struct entry *all, *e;
    int s = -1;

    if (get(name, &all) != 0)
        return -1;
    for (e = all; e != NULL; e = e->next) {
        s = open_one(e->family);
        if (s < 0)
            continue;
        if (from) {
            struct entry *own, *o;
            if (get(from, &own) != 0) {
                free(all);
                return -1;
            }
            for (o = own; o != NULL; o = o->next)
                if (use_one(s, o) == 0)
                    break;
            free(own);
            if (o == NULL)
                continue;
        }
        if (wait) {
            int r = use_one(s, e);
            free(all);
            return r;
        }
        if (use_one(s, e) == 0)
            break;
    }
    free(all);
    return s;
}
