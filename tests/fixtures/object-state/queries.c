/* Calls that often come in the same order, with and without a reason. */
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

struct buf { char *data; int used; int pos; int marks; };

/* an empty buffer has a length, too */
int put(struct buf *b, int c) { b->data = realloc(b->data, b->used + 1); b->data[b->used++] = c; b->pos = 0; return 0; }
int length(struct buf *b) { return b->used - b->pos; }
int q1(struct buf *b) { put(b, 1); return length(b); }
int q2(struct buf *b) { put(b, 2); return length(b); }
int q3(struct buf *b) { put(b, 3); return length(b); }
int q4(struct buf *b) { put(b, 4); return length(b); }
int q5(struct buf *b) { put(b, 5); return length(b); }
int only_asks(struct buf *b) { return length(b); }

/* the first byte must have been put there */
int first(struct buf *b) { return b->data[0]; }
int f1(struct buf *b) { put(b, 1); return first(b); }
int f2(struct buf *b) { put(b, 2); return first(b); }
int f3(struct buf *b) { put(b, 3); return first(b); }
int f4(struct buf *b) { put(b, 4); return first(b); }
int f5(struct buf *b) { put(b, 5); return first(b); }
int nothing_put(struct buf *b)
{
    b->marks = 0;
    return first(b); // EXPECT: object-state
}
/* somebody else may have, earlier, where the object is kept or shared */
struct owner { int n; struct buf *kept; };
int kept(struct owner *o) { return first(o->kept); }
static struct buf common;
int shared(void) { return first(&common); }

/* Finding an entry says nothing about the table's owner. */
struct entry { int id; struct entry *next; };
struct table { struct entry *all; char *out; int n; int open; };
struct entry *find(struct table *t, int id)
{
    struct entry *e;
    if (!t->all)
        return NULL;
    for (e = t->all; e; e = e->next)
        if (e->id == id)
            return e;
    return NULL;
}
int send_byte(struct table *t, int c) { t->out[t->n++] = c; return 0; }
int s1(struct table *t, int i) { if (!find(t, i)) return -1; return send_byte(t, 1); }
int s2(struct table *t, int i) { if (!find(t, i)) return -1; return send_byte(t, 2); }
int s3(struct table *t, int i) { if (!find(t, i)) return -1; return send_byte(t, 3); }
int s4(struct table *t, int i) { if (!find(t, i)) return -1; return send_byte(t, 4); }
int s5(struct table *t, int i) { if (!find(t, i)) return -1; return send_byte(t, 5); }
int hello(struct table *t) { return send_byte(t, 0); }

/* asking the owner does */
int is_open(struct table *t) { return t->open; }
int flush(struct table *t) { t->out[0] = 0; t->n = 0; return 0; }
int o1(struct table *t) { if (!is_open(t)) return -1; return flush(t); }
int o2(struct table *t) { if (!is_open(t)) return -1; return flush(t); }
int o3(struct table *t) { if (!is_open(t)) return -1; return flush(t); }
int o4(struct table *t) { if (!is_open(t)) return -1; return flush(t); }
int o5(struct table *t) { if (!is_open(t)) return -1; return flush(t); }
int not_asked(struct table *t)
{
    t->n = 1;
    return flush(t); // EXPECT: object-state
}

/* text printed twice is not an object with a history */
void say(int level, const char *fmt, ...);
void trace(const char *fmt, ...) { va_list a; va_start(a, fmt); va_end(a); }
void record(const char *fmt, ...) { va_list a; va_start(a, fmt); va_end(a); }
void v1(char *s) { trace("%s", s); record("%s", s); }
void v2(char *s) { trace("%s", s); record("%s", s); }
void v3(char *s) { trace("%s", s); record("%s", s); }
void v4(char *s) { trace("%s", s); record("%s", s); }
void v5(char *s) { trace("%s", s); record("%s", s); }
void v6(char *s) { trace("%s", s); record("%s", s); }
void v7(char *s) { trace("%s", s); record("%s", s); }
void quiet(char *s) { record("%s", s); }

/* one function, two callers that forget the same thing */
int emit(struct table *t, int v) { t->out[t->open + v] = v; return 0; }
int e1(struct table *t) { if (!t->open) return -1; return emit(t, 1); }
int e2(struct table *t) { if (!t->open) return -1; return emit(t, 2); }
int e3(struct table *t) { if (!t->open) return -1; return emit(t, 3); }
int e4(struct table *t) { if (!t->open) return -1; return emit(t, 4); }
int e5(struct table *t) { if (!t->open) return -1; return emit(t, 5); }
int e6(struct table *t) { if (!t->open) return -1; return emit(t, 6); }
int e7(struct table *t) { if (!t->open) return -1; return emit(t, 7); }
static int tail(struct table *t)
{
    return emit(t, 9); // EXPECT: object-state
}
int t1(struct table *t) { if (!t->open) return -1; return tail(t); }
int t2(struct table *t) { return tail(t); }
int t3(struct table *t) { return tail(t) + 1; }

/* what a call returned here may be known to be good; what a caller gave is not */
int transfer(int fd, struct buf *b) { b->marks += fd; return b->marks; }
int number(void);
int r1(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int r2(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int r3(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int r4(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int r5(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int r6(struct buf *b, int fd) { if (fd == -1) return -1; return transfer(fd, b); }
int own_number(struct buf *b) { int fd = number(); return transfer(fd, b); }
int given_number(struct buf *b, int fd)
{
    return transfer(fd, b); // EXPECT: object-state
}

/* a length that is taken into account needs no test */
int c1(struct buf *b) { if (b->used == 0) return 0; return b->data[0]; }
int c2(struct buf *b) { if (b->used == 0) return 0; return b->data[1]; }
int c3(struct buf *b) { if (b->used == 0) return 0; return b->data[2]; }
int c4(struct buf *b) { if (b->used == 0) return 0; return b->data[3]; }
int c5(struct buf *b) { if (b->used == 0) return 0; return b->data[4]; }
int c6(struct buf *b) { if (b->used == 0) return 0; return b->data[5]; }
int c7(struct buf *b) { if (b->used == 0) return 0; return b->data[6]; }
int c8(struct buf *b) { if (b->used == 0) return 0; return b->data[7]; }
int sum(struct buf *b) { int i, n = 0; for (i = b->used - 1; i >= 0; i--) n += b->data[i]; return n; }
int ninth(struct buf *b)
{
    return b->data[8]; // EXPECT: object-state
}

/* a pointer that is only handed on may be NULL */
static void (*release)(void *) = free;
void give_back(void *p) { release(p); }
int g1(char *p) { if (p) give_back(p); return 1; }
int g2(char *p) { if (p) give_back(p); return 2; }
int g3(char *p) { if (p) give_back(p); return 3; }
int g4(char *p) { if (p) give_back(p); return 4; }
int g5(char *p) { if (p) give_back(p); return 5; }
void g6(char *p) { give_back(p); }
