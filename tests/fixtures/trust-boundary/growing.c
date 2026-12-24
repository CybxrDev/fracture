// Positions that move on through an array for as long as there is input.
#include <ctype.h>
#include <stdio.h>
#include <string.h>

#define ROOM 32

struct samples {
    unsigned used;
    int high[ROOM];
    int low[ROOM];
};

// Every character read is one more element.
int word(FILE *f) {
    char out[64];
    int n = 0, c;
    while ((c = getc(f)) != EOF && c != ' ')
        out[n++] = c; // EXPECT: trust-boundary
    return n ? out[0] : 0;
}

int word_limited(FILE *f) {
    char out[64];
    int n = 0, c;
    while ((c = getc(f)) != EOF && c != ' ')
        if (n < 64)
            out[n++] = c;
    return n ? out[0] : 0;
}

int word_flushed(FILE *f) {
    char out[64];
    int n = 0, c;
    while ((c = getc(f)) != EOF) {
        if (n == 64) {
            fwrite(out, 1, 64, stdout);
            n = 0;
        }
        out[n++] = c;
    }
    return n;
}

// The same with a pointer.
int quoted(FILE *f) {
    char out[64], *p = out;
    int c;
    while ((c = getc(f)) != EOF && c != '"')
        *p++ = c; // EXPECT: trust-boundary
    *p = 0;
    return out[0];
}

int quoted_limited(FILE *f) {
    char out[64], *p = out;
    int c;
    while ((c = getc(f)) != EOF && c != '"')
        if (p < out + sizeof out - 1)
            *p++ = c;
    *p = 0;
    return out[0];
}

// What is left is computed first.
int quoted_with_rest(FILE *f) {
    char out[64], *p = out;
    int c;
    while ((c = getc(f)) != EOF) {
        long left = out + sizeof out - p;
        if (left <= 1)
            break;
        *p++ = c;
    }
    return out[0];
}

// The position is kept in a structure, and another writer does look at it.
static void take(struct samples *s, const char *text) {
    while (*text) {
        s->high[s->used] = *text++; // EXPECT: trust-boundary
        s->low[s->used] = 0;
        s->used++;
    }
}

static void take_limited(struct samples *s, const char *text) {
    while (*text) {
        if (s->used >= ROOM)
            break;
        s->high[s->used] = *text++;
        s->low[s->used] = 0;
        s->used++;
    }
}

int main(void) {
    struct samples s;
    char *line = NULL;
    size_t size = 0;
    memset(&s, 0, sizeof s);
    if (getline(&line, &size, stdin) > 0) {
        take_limited(&s, line);
        take(&s, line);
    }
    return s.high[0];
}

// A function called in the loop makes sure that there is room.
static int has_room(const struct samples *s) {
    return s->used < ROOM;
}

void take_if_room(struct samples *s, FILE *f) {
    int c;
    while ((c = getc(f)) != EOF) {
        if (!has_room(s))
            return;
        s->high[s->used++] = c;
    }
}

// Another count ends the loop in time.
int eight(FILE *f) {
    int out[8], n = 0, i, c;
    for (i = 0; i < 8; i++) {
        if ((c = getc(f)) == EOF)
            break;
        if (c != ' ')
            out[n++] = c;
    }
    return n ? out[0] : 0;
}

// The text comes out of an array that is no larger.
int copy_line(FILE *f) {
    char line[80], out[80], *p = out;
    const char *s = line;
    if (!fgets(line, sizeof line, f))
        return -1;
    while (*s)
        *p++ = tolower((unsigned char)*s++);
    *p = 0;
    return out[0];
}

int copy_long_line(FILE *f) {
    char line[800], out[80], *p = out;
    const char *s = line;
    if (!fgets(line, sizeof line, f))
        return -1;
    while (*s)
        *p++ = tolower((unsigned char)*s++); // EXPECT: trust-boundary
    *p = 0;
    return out[0];
}

// The length was looked at first.
static int upper(const char *name) {
    char out[16], *p = out;
    if (strlen(name) > 15)
        return 0;
    while (*name)
        *p++ = toupper((unsigned char)*name++);
    *p = 0;
    return out[0];
}

int upper_line(FILE *f) {
    char *line = NULL;
    size_t size = 0;
    return getline(&line, &size, f) > 0 ? upper(line) : 0;
}

// A number has only so many digits.
int digits(FILE *f) {
    char out[24];
    unsigned long n;
    int i = 0;
    if (fread(&n, sizeof n, 1, f) != 1)
        return -1;
    while (n) {
        out[i++] = '0' + n % 10;
        n /= 10;
    }
    return i ? out[0] : '0';
}
