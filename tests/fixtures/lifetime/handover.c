/* A pointer handed to the caller or to an object, then a local freed at a
 * shared exit. */
#include <stdlib.h>
#include <string.h>

struct request {
    char *name;
    char *body;
};

int check(const char *in, int part);

/* The local is NULL once the caller has the pointer. Any of the output
 * arguments may be NULL, so in the end any of the locals may still own its
 * string. */
int split(const char *in, char **userp, char **hostp, char **pathp)
{
    char *user = NULL, *host = NULL, *path = NULL;
    int ret = -1;

    if (userp != NULL)
        *userp = NULL;
    if (hostp != NULL)
        *hostp = NULL;
    if (pathp != NULL)
        *pathp = NULL;
    if ((user = strdup(in)) == NULL)
        goto out;
    if ((host = strdup(in)) == NULL)
        goto out;
    if ((path = strdup(in)) == NULL)
        goto out;
    if (userp != NULL) {
        *userp = user;
        user = NULL;
    }
    if (hostp != NULL) {
        *hostp = host;
        host = NULL;
    }
    if (pathp != NULL) {
        *pathp = path;
        path = NULL;
    }
    ret = 0;
out:
    free(user);
    free(host);
    free(path);
    return ret;
}

size_t use_split(const char *in)
{
    char *user, *host, *path;
    size_t n = 0;
    if (split(in, &user, &host, &path) == 0)
        n = strlen(user) + strlen(host) + strlen(path);
    free(user);
    free(host);
    free(path);
    return n;
}

/* The same, but one local is not cleared. */
int split_badly(const char *in, char **userp, char **hostp)
{
    char *user = NULL, *host = NULL;
    int ret = -1;

    if (userp != NULL)
        *userp = NULL;
    if (hostp != NULL)
        *hostp = NULL;
    if ((user = strdup(in)) == NULL)
        goto out;
    if ((host = strdup(in)) == NULL)
        goto out;
    if (userp != NULL) {
        *userp = user;
        user = NULL;
    }
    if (hostp != NULL)
        *hostp = host;
    ret = 0;
out:
    free(user);
    free(host);
    return ret;
}

size_t use_split_badly(const char *in)
{
    char *user, *host;
    size_t n = 0;
    if (split_badly(in, &user, &host) == 0)
        n = strlen(user) +
            strlen(host); // EXPECT: lifetime
    return n;
}

/* Into an object, on one of the ways to the exit. */
int fill(struct request *r, const char *in, int keep)
{
    char *copy = strdup(in);
    if (copy == NULL)
        return -1;
    if (keep) {
        r->name = copy;
        copy = NULL;
    }
    free(copy);
    return r->name != NULL && r->name[0] == 'x';
}

int fill_badly(struct request *r, const char *in, int keep)
{
    char *copy = strdup(in);
    if (copy == NULL)
        return -1;
    if (keep)
        r->name = copy;
    free(copy);
    return r->name[0] == 'x'; // EXPECT: lifetime
}

/* The pointer moves on through a second variable. */
int relay(struct request *r, const char *in, int keep)
{
    char *copy = strdup(in), *last;
    if (copy == NULL)
        return -1;
    if (keep) {
        r->body = copy;
        copy = NULL;
    }
    last = copy;
    if (in[0] == 'y')
        last = NULL;
    free(last);
    return r->body != NULL && r->body[0] == 'x';
}

/* The result tells whether the caller got the object, and the exit tests it. */
int parse(const char *in, struct request **out)
{
    struct request *r;
    int err;

    *out = NULL;
    if ((r = calloc(1, sizeof(*r))) == NULL)
        return -1;
    if ((r->name = strdup(in)) == NULL) {
        err = -1;
        goto done;
    }
    if ((err = check(in, 0)) != 0 || (err = check(in, 1)) != 0 ||
        (err = check(in, 2)) != 0 || (err = check(in, 3)) != 0 ||
        (err = check(in, 4)) != 0 || (err = check(in, 5)) != 0)
        goto done;
    *out = r;
    err = 0;
done:
    if (err != 0)
        free(r);
    return err;
}

int use_parse(const char *in)
{
    struct request *r = NULL;
    int n;
    if (parse(in, &r) != 0)
        return -1;
    n = r->name[0];
    free(r);
    return n;
}

/* The test at the exit is the wrong way round. */
int parse_badly(const char *in, struct request **out)
{
    struct request *r;
    int err;

    *out = NULL;
    if ((r = calloc(1, sizeof(*r))) == NULL)
        return -1;
    if ((err = check(in, 0)) != 0)
        goto done;
    *out = r;
    err = 0;
done:
    if (err == 0)
        free(r);
    return err;
}

int use_parse_badly(const char *in)
{
    struct request *r = NULL;
    if (parse_badly(in, &r) != 0)
        return -1;
    return r->name[0]; // EXPECT: lifetime
}

/* One string goes to one of two fields. What only reads them in between, and
 * tests them for NULL, does not change which. */
struct target {
    char *host;
    char *path;
};

static int describe(const struct target *t)
{
    int n = 0;
    if (t->host != NULL)
        n += (int)strlen(t->host);
    if (t->path != NULL)
        n += (int)strlen(t->path);
    return n;
}

int either(const char *in, int local)
{
    struct target t;
    char *name = strdup(in);
    int n;
    if (name == NULL)
        return -1;
    memset(&t, 0, sizeof(t));
    if (local)
        t.path = name;
    else
        t.host = name;
    n = describe(&t);
    free(t.host);
    free(t.path);
    return n;
}

int both(const char *in, int local)
{
    struct target t;
    char *name = strdup(in);
    int n;
    if (name == NULL)
        return -1;
    memset(&t, 0, sizeof(t));
    t.host = name;
    if (local)
        t.path = name;
    n = describe(&t);
    free(t.host);
    free(t.path); // EXPECT: lifetime
    return n;
}
