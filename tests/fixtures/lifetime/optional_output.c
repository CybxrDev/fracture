// An output argument that may be NULL: what is not handed over is freed.
#include <stdlib.h>
#include <string.h>

struct cipher {
    const char *name;
    int rounds;
};

int last_error;
int (*ask)(char *buf, int size);
char *next_line(void *in);

/* The log of errors is so large that few ways through a function can be kept
 * apart. */
#define EIGHT(DO, x) DO(x##0) DO(x##1) DO(x##2) DO(x##3) DO(x##4) DO(x##5) DO(x##6) DO(x##7)
#define ALL(DO) EIGHT(DO, a) EIGHT(DO, b) EIGHT(DO, c) EIGHT(DO, d) EIGHT(DO, e) EIGHT(DO, f)     EIGHT(DO, g) EIGHT(DO, h) EIGHT(DO, i)
#define MEMBER(x) char *x;
#define CLEAR(x) free(errors.x); errors.x = NULL;

struct { ALL(MEMBER) } errors;

static void error(int code, const char *data)
{
    ALL(CLEAR)
    last_error = code;
    if (data != NULL)
        errors.a0 = strdup(data);
}

static int read_block(void *in, char **name, char **header, char **data, long *len)
{
    char *n = next_line(in), *h = NULL, *d = NULL;
    if (n == NULL) {
        error(1, NULL);
        return 0;
    }
    if ((h = strdup(n)) == NULL || (d = strdup(n)) == NULL) {
        error(2, NULL);
        free(n);
        free(h);
        free(d);
        return 0;
    }
    *name = n;
    *header = h;
    *data = d;
    *len = strlen(d);
    return 1;
}

static int parse(char *header, struct cipher *c)
{
    c->name = NULL;
    if (header == NULL || *header == '\0')
        return 1;
    if (strncmp(header, "Type: ", 6) != 0) {
        error(3, header);
        return 0;
    }
    c->name = header + 6;
    c->rounds = 2;
    return 1;
}

static int decrypt(struct cipher *c, char *data, long *len)
{
    char buf[64];
    int n;
    if (c->name == NULL)
        return 1;
    n = ask ? ask(buf, sizeof(buf)) : 0;
    if (n <= 0) {
        error(4, NULL);
        return 0;
    }
    if (data[0] != buf[0]) {
        error(5, data);
        return 0;
    }
    *len -= 1;
    return 1;
}

static int read_bytes(char **pdata, long *plen, char **pname, const char *want, void *in)
{
    struct cipher c;
    char *name = NULL, *header = NULL, *data = NULL;
    long len;
    int ret = 0;

    for (;;) {
        if (!read_block(in, &name, &header, &data, &len)) {
            if (last_error == 1)
                error(6, want);
            return 0;
        }
        if (strcmp(name, want) == 0)
            break;
        free(name);
        free(header);
        free(data);
    }
    if (!parse(header, &c))
        goto err;
    if (!decrypt(&c, data, &len))
        goto err;
    *pdata = data;
    *plen = len;
    if (pname)
        *pname = name;
    ret = 1;
err:
    if (!ret || !pname)
        free(name);
    free(header);
    if (!ret)
        free(data);
    return ret;
}

/* Frees the name just when it was handed over. */
static int read_bytes_badly(char **pdata, long *plen, char **pname, const char *want, void *in)
{
    struct cipher c;
    char *name = NULL, *header = NULL, *data = NULL;
    long len;
    int ret = 0;

    for (;;) {
        if (!read_block(in, &name, &header, &data, &len)) {
            if (last_error == 1)
                error(6, want);
            return 0;
        }
        if (strcmp(name, want) == 0)
            break;
        free(name);
        free(header);
        free(data);
    }
    if (!parse(header, &c))
        goto err;
    if (!decrypt(&c, data, &len))
        goto err;
    *pdata = data;
    *plen = len;
    if (pname)
        *pname = name;
    ret = 1;
err:
    if (!ret || pname)
        free(name);
    free(header);
    if (!ret)
        free(data);
    return ret;
}

int read_key(void *in)
{
    char *name = NULL, *data = NULL;
    long len;
    int kind;

    if (!read_bytes(&data, &len, &name, "KEY", in))
        return -1;
    kind = strcmp(name, "PRIVATE KEY") == 0;
    free(name);
    free(data);
    return kind;
}

int read_key_badly(void *in)
{
    char *name = NULL, *data = NULL;
    long len;
    int kind;

    if (!read_bytes_badly(&data, &len, &name, "KEY", in))
        return -1;
    kind = strcmp(name, "PRIVATE KEY") == 0; // EXPECT: lifetime
    free(name);
    free(data);
    return kind;
}
