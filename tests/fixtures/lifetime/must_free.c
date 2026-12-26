/* A flag says whether a variable still holds the caller's pointer or a copy. */
#include <stdlib.h>
#include <string.h>

struct blob {
    char *data;
    size_t len;
};

int decode(const struct blob *in, struct blob *out);
int parse(const char *data, size_t len);
int log_error(const char *what);

/* Frees the copy only. */
int import(struct blob *in, int armoured)
{
    struct blob b;
    int must_free = 0, r;

    b.data = in->data;
    b.len = in->len;
    if (armoured) {
        b.data = strdup(in->data);
        if (b.data == NULL)
            return -1;
        b.len = strlen(b.data);
        must_free = 1;
    }
    r = parse(b.data, b.len);
    if (r < 0)
        log_error("parse");
    if (r > 0)
        r = log_error("trailing data");
    if (must_free)
        free(b.data);
    return r;
}

int load(struct blob *file, int armoured)
{
    int r = import(file, armoured);
    free(file->data);
    return r;
}

/* Sets the flag for the caller's pointer too. */
int import_badly(struct blob *in, int armoured)
{
    struct blob b;
    int must_free = 0, r;

    b.data = in->data;
    b.len = in->len;
    if (armoured) {
        b.data = strdup(in->data);
        if (b.data == NULL)
            return -1;
        b.len = strlen(b.data);
    }
    must_free = 1;
    r = parse(b.data, b.len);
    if (r < 0)
        log_error("parse");
    if (r > 0)
        r = log_error("trailing data");
    if (must_free)
        free(b.data);
    return r;
}

int load_badly(struct blob *file, int armoured)
{
    int r = import_badly(file, armoured);
    free(file->data); // EXPECT: lifetime
    return r;
}

/* Replaces the name it was given, as often as the input says so. */
char *last_name(char *name, const char **words)
{
    char *found = name;
    int ours = 0;

    while (*words) {
        if (strcmp(*words, "name") == 0) {
            if (ours)
                free(found);
            found = strdup(*words);
            if (found == NULL)
                return NULL;
            ours = 1;
        } else if (strcmp(*words, "end") == 0) {
            break;
        }
        words++;
    }
    if (ours)
        log_error(found);
    if (ours)
        free(found);
    return name;
}

size_t name_length(char *name, const char **words)
{
    last_name(name, words);
    return strlen(name);
}

/* The flag is cleared, but the pointer is not put back. */
char *last_name_badly(char *name, const char **words)
{
    char *found = name;
    int ours = 0;

    if (*words) {
        found = strdup(*words);
        if (found == NULL)
            return NULL;
        ours = 1;
    }
    if (log_error("names"))
        ours = !ours;
    if (ours)
        free(found);
    return name;
}

size_t name_length_badly(char *name, const char **words)
{
    last_name_badly(name, words);
    return strlen(name); // EXPECT: lifetime
}

struct part {
    int encoding;
    struct part *inner;
    char *text;
};

struct part *decode_part(struct part *p);
int show(struct part *p);

/* The same test twice, on something that does not change in between. */
int show_message(struct part *p)
{
    struct part *b;
    int r = 0;

    if (p->encoding == 3 || p->encoding == 5) {
        b = malloc(sizeof(*b));
        if (b == NULL)
            return -1;
        memset(b, 0, sizeof(*b));
    } else {
        b = p;
    }
    if (b->inner != NULL)
        r = parse("x", 1);
    if (p->encoding == 3 || p->encoding == 5)
        free(b);
    return r;
}

int show_all(struct part *p)
{
    if (show_message(p) < 0)
        return p->encoding;
    return p->inner != NULL;
}

/* Not quite the same test. */
int show_message_badly(struct part *p)
{
    struct part *b;
    int r = 0;

    if (p->encoding == 3 || p->encoding == 5) {
        b = malloc(sizeof(*b));
        if (b == NULL)
            return -1;
        memset(b, 0, sizeof(*b));
    } else {
        b = p;
    }
    if (b->inner != NULL)
        r = parse("x", 1);
    if (p->encoding >= 3)
        free(b);
    return r;
}

int show_all_badly(struct part *p)
{
    if (show_message_badly(p) < 0)
        return p->encoding; // EXPECT: lifetime
    return p->inner != NULL;
}

/* A state machine replaces its own copies; `ours` tells them from the caller's. */
int read_account(const char *host, char **name, char **words)
{
    char *login = *name;
    int ours = 0, known = login && *login;
    int state = 0, next_is_login = 0, found = 0;

    while (*words) {
        char *w = *words++;

        switch (state) {
        case 0:
            if (strcmp(w, "machine") == 0)
                state = 1;
            else if (strcmp(w, "default") == 0) {
                state = 2;
                found = 1;
            }
            break;
        case 1:
            if (strcmp(w, host) == 0) {
                state = 2;
                found = 1;
            } else {
                state = 0;
            }
            break;
        case 2:
            if (next_is_login) {
                if (!known) {
                    if (ours) {
                        free(login);
                        ours = 0;
                    }
                    login = strdup(w);
                    if (!login) {
                        found = 0;
                        goto out;
                    }
                    ours = 1;
                }
                next_is_login = 0;
            } else if (strcmp(w, "login") == 0) {
                next_is_login = 1;
            } else if (strcmp(w, "machine") == 0) {
                state = 1;
            }
            break;
        }
    }
out:
    if (found) {
        if (ours) {
            if (*name)
                free(*name);
            *name = login;
        }
    } else {
        if (ours)
            free(login);
    }
    return found;
}

/* Frees whatever is there, the caller's as well. */
int read_account_badly(const char *host, char **name, char **words)
{
    char *login = *name;
    int ours = 0, known = login && *login;
    int state = 0, next_is_login = 0, found = 0;

    while (*words) {
        char *w = *words++;

        switch (state) {
        case 0:
            if (strcmp(w, "machine") == 0)
                state = 1;
            else if (strcmp(w, "default") == 0) {
                state = 2;
                found = 1;
            }
            break;
        case 1:
            if (strcmp(w, host) == 0) {
                state = 2;
                found = 1;
            } else {
                state = 0;
            }
            break;
        case 2:
            if (next_is_login) {
                if (!known) {
                    if (login) {
                        free(login);
                        ours = 0;
                    }
                    login = strdup(w);
                    if (!login) {
                        found = 0;
                        goto out;
                    }
                    ours = 1;
                }
                next_is_login = 0;
            } else if (strcmp(w, "login") == 0) {
                next_is_login = 1;
            } else if (strcmp(w, "machine") == 0) {
                state = 1;
            }
            break;
        }
    }
out:
    if (found) {
        if (ours) {
            if (*name)
                free(*name); // EXPECT: lifetime
            *name = login;
        }
    } else {
        if (ours)
            free(login);
    }
    return found;
}

void decide(int *flag);

/* Something else changes the flag after the ways have met. */
int read_account_changed(const char *host, char **name, char **words)
{
    char *login = *name;
    int ours = 0, known = login && *login;
    int state = 0, next_is_login = 0, found = 0;

    while (*words) {
        char *w = *words++;

        switch (state) {
        case 0:
            if (strcmp(w, "machine") == 0)
                state = 1;
            else if (strcmp(w, "default") == 0) {
                state = 2;
                found = 1;
            }
            break;
        case 1:
            if (strcmp(w, host) == 0) {
                state = 2;
                found = 1;
            } else {
                state = 0;
            }
            break;
        case 2:
            if (next_is_login) {
                if (!known) {
                    if (ours) {
                        free(login);
                        ours = 0;
                    }
                    login = strdup(w);
                    if (!login) {
                        found = 0;
                        goto out;
                    }
                    ours = 1;
                }
                next_is_login = 0;
            } else if (strcmp(w, "login") == 0) {
                next_is_login = 1;
            } else if (strcmp(w, "machine") == 0) {
                state = 1;
            }
            break;
        }
    }
out:
    decide(&ours);
    if (found) {
        if (ours) {
            if (*name)
                free(*name);
            *name = login;
        }
    } else {
        if (ours)
            free(login);
    }
    return found;
}

size_t use_account(const char *host, char *name, char **words)
{
    char *n = name;

    if (read_account(host, &n, words))
        return 0;
    return strlen(name);
}

size_t use_account_changed(const char *host, char *name, char **words)
{
    char *n = name;

    if (read_account_changed(host, &n, words))
        return 0;
    return strlen(name); // EXPECT: lifetime
}
