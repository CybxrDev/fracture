/* Bytes that arrive from outside and are used as a string without a zero. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

/* The buffer is as large as what is read. */
int whole_buffer(int fd) {
    char line[64];
    ssize_t n = read(fd, line, sizeof(line));
    if (n <= 0)
        return -1;
    return (int)strlen(line); // EXPECT: object-state
}

/* There is room for a zero, but nobody stores one. */
int one_less(int fd) {
    char line[64];
    if (recv(fd, line, sizeof(line) - 1, 0) <= 0)
        return -1;
    return atoi(line); // EXPECT: object-state
}

/* Allocated with exactly the length the file gives. */
char *exact_heap(FILE *in) {
    unsigned len;
    if (fread(&len, sizeof(len), 1, in) != 1 || len == 0 || len > 4096)
        return NULL;
    char *text = malloc(len);
    if (!text)
        return NULL;
    if (fread(text, 1, len, in) != len) {
        free(text);
        return NULL;
    }
    char *copy = strdup(text); // EXPECT: object-state
    free(text);
    return copy;
}

/* A zero at the front is overwritten at once. */
void zero_in_front(int fd) {
    char word[32];
    word[0] = '\0';
    if (read(fd, word, sizeof(word)) > 0)
        printf("got %s\n", word); // EXPECT: object-state
}

/* Cleared, but filled to the last byte. */
void cleared_to_the_brim(int fd) {
    char word[32];
    memset(word, 0, sizeof(word));
    if (read(fd, word, sizeof(word)) > 0)
        puts(word); // EXPECT: object-state
}

/* Through a wrapper that fills and one that reads. */
static int read_all(int fd, char *to, size_t want) {
    size_t have = 0;
    while (have < want) {
        ssize_t n = read(fd, to + have, want - have);
        if (n <= 0)
            return -1;
        have += (size_t)n;
    }
    return 0;
}

static int is_hello(const char *word) {
    return strcmp(word, "hello") == 0; // EXPECT: object-state
}

int through_calls(int fd) {
    char word[5];
    if (read_all(fd, word, sizeof(word)) != 0)
        return -1;
    return is_hello(word);
}

/* Through a field of an object that is handed back. */
struct entry {
    char *title;
    unsigned size;
};

static struct entry *load(FILE *in) {
    struct entry *e = calloc(1, sizeof(*e));
    if (!e)
        return NULL;
    if (fread(&e->size, sizeof(e->size), 1, in) != 1 || e->size < 1 || !(e->title = malloc(e->size))) {
        free(e);
        return NULL;
    }
    if (fread(e->title, 1, e->size, in) != e->size) {
        free(e->title);
        free(e);
        return NULL;
    }
    return e;
}

static struct entry *next_entry(FILE *in, int skip) {
    if (skip)
        fseek(in, skip, SEEK_CUR);
    return load(in);
}

static void complain(const char *format, ...) {
    char out[256];
    va_list values;
    va_start(values, format);
    vsnprintf(out, sizeof(out), format, values);
    va_end(values);
    fputs(out, stderr);
}

void show_entry(FILE *in) {
    struct entry *e = next_entry(in, 4);
    if (!e)
        return;
    complain("entry %s\n", e->title); // EXPECT: object-state
    free(e->title);
    free(e);
}

/* A part of a message, copied with the length the message gives. */
size_t copied_part(int fd) {
    unsigned char msg[300];
    if (read(fd, msg, sizeof(msg)) < 260)
        return 0;
    size_t len = msg[0];
    char *name = malloc(len + 1);
    if (!name)
        return 0;
    memcpy(name, msg + 1, len);
    size_t n = strlen(name); // EXPECT: object-state
    free(name);
    return n;
}

/* The length of a string does not count its zero. */
size_t without_the_zero(const char *from) {
    size_t len = strlen(from);
    char *copy = malloc(len);
    if (!copy)
        return 0;
    memcpy(copy, from, len);
    size_t n = strlen(copy); // EXPECT: object-state
    free(copy);
    return n;
}

/* strncpy stores no zero if the text is as long as the buffer. */
void full_strncpy(const char *from) {
    char name[16];
    strncpy(name, from, sizeof(name));
    printf("%s\n", name); // EXPECT: object-state
}

/* One field of a structure that arrives as a whole. */
struct request {
    unsigned kind;
    char user[12];
};

void field_of_a_message(int fd) {
    struct request r;
    if (recv(fd, &r, sizeof(r), 0) != sizeof(r))
        return;
    printf("%u from %s\n", r.kind, r.user); // EXPECT: object-state
}

/* Refusing a full buffer does not help if the rest was never cleared. */
int refused_but_not_cleared(const char *link) {
    char to[64];
    ssize_t n = readlink(link, to, sizeof(to));
    if (n < 0 || (size_t)n >= sizeof(to))
        return -1;
    return (int)strlen(to); // EXPECT: object-state
}

/* Cleared, but a full buffer is taken as well. */
int full_is_accepted(const char *link) {
    char to[64];
    memset(to, 0, sizeof(to));
    ssize_t n = readlink(link, to, sizeof(to));
    if (n < 0)
        return -1;
    return (int)strlen(to); // EXPECT: object-state
}
