/* Objects whose fields are all set, one way or another. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* the allocator clears */
struct a { int x, y; struct a *next; };
static struct a *a_list;
void a_add(int x) { struct a *p = calloc(1, sizeof *p); if (!p) return; p->x = x; a_list = p; }
int a_use(void) { return a_list->y + (a_list->next != NULL); }

/* memset */
struct b { int x, y; };
static struct b *b_one;
void b_add(int x) { struct b *p = malloc(sizeof *p); if (!p) return; memset(p, 0, sizeof *p); p->x = x; b_one = p; }
int b_use(void) { return b_one->x + b_one->y; }

/* memset of what follows the first field */
struct b2 { int x, y, z; };
static struct b2 *b2_one;
void b2_add(int x)
{
    struct b2 *p = malloc(sizeof *p);
    if (!p)
        return;
    p->x = x;
    memset(&p->y, 0, sizeof *p - sizeof p->x);
    b2_one = p;
}
int b2_use(void) { return b2_one->x + b2_one->z; }

/* a whole structure is assigned */
struct c { int x, y; };
static struct c *c_one, *c_two;
void c_add(struct c *from) { struct c *p = malloc(sizeof *p); if (!p) return; *p = *from; c_one = p; }
void c_lit(int x) { struct c *p = malloc(sizeof *p); if (!p) return; *p = (struct c){ .x = x }; c_two = p; }
int c_use(void) { return c_one->y + c_two->y; }

/* a helper sets the rest, given the object or something that leads to it */
struct d { int x, y, z; };
struct owner { struct d *priv; };
static void d_init(struct d *p) { p->y = 0; }
static void owner_init(struct owner *o) { o->priv->z = 0; }
int d_add(struct owner *o)
{
    struct d *p = malloc(sizeof *p);
    if (!p)
        return -1;
    p->x = 1;
    d_init(p);
    o->priv = p;
    owner_init(o);
    return 0;
}
int d_use(struct owner *o) { return o->priv->x + o->priv->y + o->priv->z; }

/* an allocator of its own, with a list of free blocks, that clears */
static void *pool_free;
void *pool_get(size_t n)
{
    void *p = pool_free;
    if (p)
        pool_free = *(void **)p;
    else
        p = malloc(n);
    if (p)
        memset(p, 0, n);
    return p;
}
struct e { int x, y; };
static struct e *e_one;
void e_add(int x) { struct e *p = pool_get(sizeof *p); if (!p) return; p->x = x; e_one = p; }
int e_use(void) { return e_one->x + e_one->y; }

/* the caller sets it afterwards */
struct f { int x, y; };
static struct f *f_one;
static struct f *f_new(int x) { struct f *p = malloc(sizeof *p); if (!p) exit(1); p->x = x; return p; }
void f_add(void) { struct f *p = f_new(1); p->y = 2; f_one = p; }
int f_use(void) { return f_one->x + f_one->y; }

/* a kind that the maker sets says that there is nothing to read */
enum { PLAIN, NAMED };
struct g { int kind; char *name; };
static struct g *g_one;
void g_plain(void) { struct g *p = malloc(sizeof *p); if (!p) return; p->kind = PLAIN; g_one = p; }
void g_named(const char *s) { struct g *p = malloc(sizeof *p); if (!p) return; p->kind = NAMED; p->name = strdup(s); g_one = p; }
void g_show(void) { if (g_one->kind == NAMED) puts(g_one->name); }
static void g_print(struct g *g) { puts(g->name); }
void g_print_all(void) { if (g_one->kind == NAMED) g_print(g_one); }

/* a buffer of which a count says how much is used */
struct h { int n; int slots[16]; char text[32]; };
static struct h *h_one;
void h_add(void) { struct h *p = malloc(sizeof *p); if (!p) return; p->n = 0; h_one = p; }
int h_sum(void) { int i, s = 0; for (i = 0; i < h_one->n; i++) s += h_one->slots[i]; return s; }

/* a union: the member read is another name for the one that was set */
struct i { int kind; union { int number; char *text; } u; };
static struct i *i_one;
void i_add(int n) { struct i *p = malloc(sizeof *p); if (!p) return; p->kind = 0; p->u.number = n; i_one = p; }
int i_use(void) { return i_one->u.text != NULL; }

/* bit-fields are set one by one, and all of them are */
struct j { unsigned on : 1; unsigned level : 3; };
static struct j *j_one;
void j_add(void) { struct j *p = malloc(sizeof *p); if (!p) return; p->on = 1; p->level = 0; j_one = p; }
int j_use(void) { return j_one->on + j_one->level; }

/* memory for several objects, or for bytes, is not one object */
struct k { int x, y; };
static struct k *k_all;
void k_make(int n) { int i; struct k *p = malloc(n * sizeof *p); if (!p) return; for (i = 0; i < n; i++) p[i].x = i, p[i].y = 0; k_all = p; }
int k_use(int i) { return k_all[i].x + k_all[i].y; }

/* the reader sets it first */
struct l { int x, last; };
static struct l *l_one;
void l_add(void) { struct l *p = malloc(sizeof *p); if (!p) return; p->x = 0; l_one = p; }
int l_use(void) { l_one->last = 1; return l_one->x + l_one->last; }

/* never given to anybody */
struct m { int x, y; struct m *next; };
int m_count(int n)
{
    struct m *top = NULL, *p;
    int sum = 0;
    while (n-- > 0) {
        if (!(p = malloc(sizeof *p)))
            return -1;
        p->x = n;
        p->next = top;
        top = p;
    }
    for (p = top; p; p = p->next)
        sum += p->x;
    return sum;
}

/* a wrapper that reads into the object, and one that takes a field */
struct o { int x; char *name; int len; };
static struct o *o_one;
int take(char **out, int *len);
void o_add(FILE *f)
{
    struct o *p = malloc(sizeof *p);
    if (!p)
        return;
    if (f) {
        if (fread(p, sizeof *p, 1, f) != 1) {
            free(p);
            return;
        }
    } else {
        p->x = 0;
        take(&p->name, &p->len);
    }
    o_one = p;
}
int o_use(void) { return o_one->x + o_one->len + (o_one->name != NULL); }
