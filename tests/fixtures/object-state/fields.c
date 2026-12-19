/* What most code tests before it uses a field. */
#include <stddef.h>

enum kind { NONE, TEXT, NUMBER, LIST };
struct value {
    enum kind kind;
    union {
        char *text;
        long number;
        struct value *list;
    } u;
    char *name;
    int *cache;
};

int t1(struct value *v) { return v->kind == TEXT ? v->u.text[0] : 0; }
int t2(struct value *v) { if (v->kind != TEXT) return -1; return v->u.text[1]; }
int t3(struct value *v) { switch (v->kind) { case TEXT: return v->u.text[2]; default: return 0; } }
int t4(struct value *v) { if (v->kind == TEXT) v->u.text[0] = 0; return 0; }
int t5(struct value *v) { if (v->kind == TEXT) return v->u.text[4]; return 0; }
int any_kind(struct value *v)
{
    return v->u.text[0]; // EXPECT: object-state
}
static int text_at(struct value *v, int i) { return v->u.text[i]; }
int t6(struct value *v) { if (v->kind != TEXT) return 0; return text_at(v, 1); }
void make_text(struct value *v, char *s) { v->kind = TEXT; v->u.text = s; v->u.text[0] = 0; }

/* a pointer field that may be missing */
int n1(struct value *v) { if (!v->cache) return 0; return v->cache[0]; }
int n2(struct value *v) { if (v->cache) return *v->cache; return 1; }
int n3(struct value *v) { return v->cache != NULL ? v->cache[1] : 0; }
int n4(struct value *v) { if (v->cache == NULL) return 0; return v->cache[2]; }
int n5(struct value *v)
{
    return v->cache[3]; // EXPECT: object-state
}
int n6(struct value *v, int *c) { v->cache = c; return v->cache[0]; }
