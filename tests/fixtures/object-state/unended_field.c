/* The buffer is a field, and the object goes to code that is called by others. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct label {
    char *words;
    int used;
};

struct label *read_label(FILE *in, unsigned len) {
    struct label *l = malloc(sizeof(*l));
    if (!l)
        return NULL;
    l->used = 0;
    l->words = malloc(len);
    if (!l->words || fread(l->words, 1, len, in) != len) {
        free(l->words);
        free(l);
        return NULL;
    }
    return l;
}

void print_label(const struct label *l) {
    printf("%s\n", l->words); // EXPECT: object-state
}

/* The same with a zero at the end. */
struct tag {
    char *words;
    int used;
};

struct tag *read_tag(FILE *in, unsigned len) {
    struct tag *t = malloc(sizeof(*t));
    if (!t)
        return NULL;
    t->used = 0;
    t->words = malloc(len + 1u);
    if (!t->words || fread(t->words, 1, len, in) != len) {
        free(t->words);
        free(t);
        return NULL;
    }
    t->words[len] = '\0';
    return t;
}

void print_tag(const struct tag *t) {
    printf("%s\n", t->words);
}
