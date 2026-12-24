/* What most users of an object establish first. */
#include <stdlib.h>
#include <string.h>

struct link {
    int ready;
    int count;
    int size;
    char *out;
    char *key;
    struct link *next;
};

int emit(struct link *l, int v)
{
    l->out[l->count + l->ready] = v;
    return 0;
}

/* most callers know that the link is ready */
int a1(struct link *l) { if (!l->ready) return -1; return emit(l, 1); }
int a2(struct link *l) { if (l->ready) return emit(l, 2); return 0; }
int a3(struct link *l) { if (l->ready == 0) return -1; l->count = 1; return emit(l, 3); }
int a4(struct link *l, int x) { if (x) return 0; if (!l->ready) return -1; return emit(l, 4); }
int a5(struct link *l) { if (!l->ready) return -1; return emit(l, 5); }
int forgot(struct link *l)
{
    l->count = 0;
    return emit(l, 6); // EXPECT: object-state
}

/* a check by all callers */
static int tail(struct link *l) { return emit(l, 7); }
int b1(struct link *l) { if (!l->ready) return -1; return tail(l); }
int b2(struct link *l) { return l->ready ? tail(l) : 0; }

/* a check hidden in a helper */
static int usable(struct link *l) { return l && l->ready; }
int c1(struct link *l) { if (!usable(l)) return -1; return emit(l, 8); }

/* a constructor, and code that sets the field itself */
struct link *link_new(void)
{
    struct link *l = malloc(sizeof *l);
    if (!l)
        return NULL;
    l->out = malloc(8);
    emit(l, 0);
    return l;
}
void link_start(struct link *l) { l->ready = 1; emit(l, 9); }
void link_reset(struct link *l) { memset(l, 0, sizeof *l); emit(l, 9); }

/* most callers prepare the object by a call */
void load_key(struct link *l) { l->key = "k"; }
/* and link_new does not set it either */
int sign(struct link *l) { return l->key[0]; } // EXPECT: object-state
int d1(struct link *l) { load_key(l); return sign(l); }
int d2(struct link *l) { load_key(l); l->count++; return sign(l); }
int d3(struct link *l) { load_key(l); return sign(l) + 1; }
int d4(struct link *l) { load_key(l); return sign(l) + 2; }
int d5(struct link *l) { load_key(l); return sign(l) + 3; }
static void load_all(struct link *l) { load_key(l); }
int d6(struct link *l) { load_all(l); return sign(l) + 3; }
int unprepared(struct link *l)
{
    return sign(l); // EXPECT: object-state
}

/* a check of the argument itself */
int grow(struct link *l, int n) { l->out = l->out + n; l->size += n; return l->size; }
int e1(struct link *l, int n) { if (n > 100) return -1; return grow(l, n); }
int e2(struct link *l, int n) { if (n > 50) return -1; return grow(l, n); }
int e3(struct link *l, int n) { if (n <= 100) return grow(l, n); return 0; }
int e4(struct link *l, int n) { if (n >= 100) return -1; return grow(l, n); }
int e5(struct link *l) { return grow(l, 8); }
int unbounded(struct link *l, int n)
{
    return grow(l, n); // EXPECT: object-state
}
