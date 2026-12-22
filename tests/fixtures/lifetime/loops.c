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
