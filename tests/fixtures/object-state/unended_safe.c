/* Near-identical to unended.c, but something always ends the string, or
 * nothing reads up to a zero. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

int zero_at_the_length(int fd) {
    char line[64];
    ssize_t n = read(fd, line, sizeof(line) - 1);
    if (n <= 0)
        return -1;
    line[n] = '\0';
    return (int)strlen(line);
}

int zero_at_the_last_index(int fd) {
    char line[64];
    if (recv(fd, line, sizeof(line), 0) <= 0)
        return -1;
    line[sizeof(line) - 1] = 0;
    return atoi(line);
}

int zero_stored_before(int fd) {
    char line[64];
    line[63] = 0;
    if (recv(fd, line, sizeof(line) - 1, 0) <= 0)
        return -1;
    return atoi(line);
}

int initialised(int fd) {
    char line[64] = {0};
    if (recv(fd, line, sizeof(line) - 1, 0) <= 0)
        return -1;
    return atoi(line);
}

int cleared(int fd) {
    char line[64];
    memset(line, 0, sizeof(line));
    if (read(fd, line, sizeof(line) - 1) <= 0)
        return -1;
    return atoi(line);
}

static char shared_line[64];
int in_static_memory(int fd) {
    if (read(fd, shared_line, sizeof(shared_line) - 1) <= 0)
        return -1;
    return atoi(shared_line);
}

char *one_more_and_cleared(FILE *in, unsigned len) {
    char *text = calloc(len + 1u, 1);
    if (!text)
        return NULL;
    if (fread(text, 1, len, in) != len) {
        free(text);
        return NULL;
    }
    char *copy = strdup(text);
    free(text);
    return copy;
}

char *one_more_and_ended(FILE *in, unsigned len) {
    size_t room = len + 1u;
    char *text = malloc(room);
    if (!text)
        return NULL;
    text[len] = 0;
    if (fread(text, 1, len, in) != len) {
        free(text);
        return NULL;
    }
    char *copy = strdup(text);
    free(text);
    return copy;
}

void ended_through_a_pointer(int fd) {
    char word[32];
    ssize_t n = read(fd, word, sizeof(word) - 1);
    if (n < 0)
        return;
    char *end = word + n;
    *end = '\0';
    printf("got %s\n", word);
}

static void finish(char *text, size_t len) {
    text[len] = '\0';
}

void ended_by_a_callee(int fd) {
    char word[32];
    ssize_t n = read(fd, word, sizeof(word) - 1);
    if (n < 0)
        return;
    finish(word, (size_t)n);
    puts(word);
}

/* The wrapper leaves the zero to its callers, who see to it. */
static ssize_t read_some(int fd, char *to, size_t want) {
    return read(fd, to, want);
}

void ended_by_the_caller(int fd) {
    char word[32];
    ssize_t n = read_some(fd, word, sizeof(word) - 1);
    if (n < 0)
        return;
    word[n] = 0;
    puts(word);
}

/* The wrapper sees to it. */
static ssize_t read_text(int fd, char *to, size_t room) {
    ssize_t n = read(fd, to, room - 1);
    to[n < 0 ? 0 : n] = '\0';
    return n;
}

void ended_by_the_wrapper(int fd) {
    char word[32];
    if (read_text(fd, word, sizeof(word)) > 0)
        puts(word);
}

struct entry {
    char *title;
    unsigned size;
};

static struct entry *load(FILE *in) {
    struct entry *e = calloc(1, sizeof(*e));
    if (!e)
        return NULL;
    if (fread(&e->size, sizeof(e->size), 1, in) != 1 || e->size > 4096 || !(e->title = malloc(e->size + 1))) {
        free(e);
        return NULL;
    }
    if (fread(e->title, 1, e->size, in) != e->size) {
        free(e->title);
        free(e);
        return NULL;
    }
    e->title[e->size] = '\0';
    return e;
}

void show_entry(FILE *in) {
    struct entry *e = load(in);
    if (!e)
        return;
    printf("entry %s\n", e->title);
    free(e->title);
    free(e);
}

/* Copies that take the zero along. */
size_t copies_with_the_zero(const char *from) {
    size_t len = strlen(from) + 1;
    char *copy = malloc(len);
    char *again = malloc(strlen(from) + 1);
    char fixed[8];
    if (!copy || !again)
        return 0;
    memcpy(copy, from, len);
    memcpy(again, from, strlen(from) + 1);
    memcpy(fixed, "abc", sizeof("abc"));
    size_t n = strlen(copy) + strlen(again) + strlen(fixed);
    free(copy);
    free(again);
    return n;
}

void other_ways_to_copy(const char *from, FILE *in) {
    char a[16], b[16], c[16];
    strncpy(a, from, sizeof(a) - 1);
    a[sizeof(a) - 1] = '\0';
    snprintf(b, sizeof(b), "%s", from);
    if (!fgets(c, sizeof(c), in))
        return;
    printf("%s %s %s\n", a, b, c);
}

/* Uses with a limit. */
int limited(int fd) {
    char word[32];
    ssize_t n = read(fd, word, sizeof(word));
    if (n < 4)
        return -1;
    printf("%.*s\n", (int)n, word);
    printf("%.8s\n", word);
    fwrite(word, 1, (size_t)n, stdout);
    return memcmp(word, "abcd", 4) == 0 || strncmp(word, "efgh", 4) == 0 || strnlen(word, (size_t)n) == 3;
}

/* The zero is looked for first. */
int searched(int fd) {
    char word[32];
    ssize_t n = read(fd, word, sizeof(word));
    if (n <= 0 || !memchr(word, '\0', (size_t)n))
        return -1;
    return atoi(word);
}

int last_byte_tested(int fd) {
    char word[32];
    ssize_t n = read(fd, word, sizeof(word));
    if (n <= 0 || word[n - 1] != '\0')
        return -1;
    return atoi(word);
}

/* The buffer is used for something else in between. */
void used_again(int fd, int number) {
    char word[32];
    if (read(fd, word, sizeof(word)) < 0)
        return;
    write(1, word, sizeof(word));
    snprintf(word, sizeof(word), "%d", number);
    puts(word);
}

/* Round after round. */
void rounds(int fd) {
    char word[32];
    ssize_t n;
    while ((n = read(fd, word, sizeof(word) - 1)) > 0) {
        word[n] = '\0';
        fputs(word, stdout);
    }
}

/* realloc keeps what was there; the zero comes last. */
char *growing(FILE *in) {
    size_t have = 0, room = 128;
    char *text = malloc(room);
    while (text) {
        size_t n = fread(text + have, 1, room - have, in);
        have += n;
        if (have < room)
            break;
        room *= 2;
        char *more = realloc(text, room);
        if (!more) {
            free(text);
            return NULL;
        }
        text = more;
    }
    if (!text)
        return NULL;
    text[have] = '\0';
    char *copy = strdup(text);
    free(text);
    return copy;
}

/* The zero stays where it is from round to round. */
static int is_blank(const char *text) {
    if (text[0] == '\0')
        return 1;
    return strlen(text) == strspn(text, " ");
}

int same_zero_each_round(FILE *in, int width) {
    int blank = 0;
    char *row = malloc(300);
    char *cell = malloc((size_t)width + 1);
    if (!row || !cell)
        return -1;
    cell[width] = 0;
    while (fread(row, 300, 1, in) == 1) {
        memcpy(cell, row + 20, (size_t)width);
        blank += is_blank(cell);
    }
    free(row);
    free(cell);
    return blank;
}

/* Edits inside a string that keep its end. */
void edited_in_place(char *text) {
    char name[64];
    snprintf(name, sizeof(name) - 2, "%s", text);
    memmove(name + 2, name, strlen(name) + 1);
    memcpy(name, "._", 2);
    puts(name);
    memmove(text, text + 1, strlen(text));
    puts(text);
}

/* A zero in the field behind it. */
struct greeting {
    char magic[4];
    unsigned version;
};

void next_field(int fd) {
    struct greeting g;
    if (recv(fd, &g, sizeof(g), 0) != sizeof(g))
        return;
    g.version = 0;
    printf("%s\n", g.magic);
}

/* All of it is cleared, and a full buffer is refused. */
int refused_if_full(const char *link) {
    char to[64];
    memset(to, 0, sizeof(to));
    int n = readlink(link, to, sizeof(to));
    if (n < 0 || n >= sizeof(to))
        return -1;
    return (int)strlen(to);
}

/* One byte is looked at, not a string. */
void one_byte(FILE *f, const char *name, int plain) {
    char buf[64];
    if (fread(buf, 1, 1, f) != 1)
        return;
    if (buf[0] != '\n')
        fputc('\n', f);
    if (plain)
        snprintf(buf, sizeof(buf), "%s", name);
    fprintf(f, "%s", buf);
}
