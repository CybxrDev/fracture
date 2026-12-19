#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <stdio.h>
/* Handlers registered by a call and run in a loop; the state is one pointer away. */
enum st { S_INIT = 0, S_KEXSENT, S_NEWKEYS, S_AUTH, S_DONE };
struct kex { enum st state; int flags; };
struct conn { struct kex *kex; int authed; char *user; int fd; };
typedef int (*hfn)(int, unsigned, struct conn *);
static hfn tab[32];
void reg(int t, hfn f) { tab[t] = f; }
static int apply(struct conn *c) { c->authed = 1; c->user = "x"; return 0; }
static int h1(int t, unsigned s, struct conn *c) { struct kex *k = c->kex; if (k->state != S_INIT) return -1; k->state = S_KEXSENT; return 0; }
static int h2(int t, unsigned s, struct conn *c) { struct kex *k = c->kex; if (k->state != S_KEXSENT) return -1; k->state = S_NEWKEYS; return 0; }
static int h3(int t, unsigned s, struct conn *c) { if (c->kex->state != S_NEWKEYS) return -1; c->kex->state = S_AUTH; return apply(c); }
static int h4(int t, unsigned s, struct conn *c) { c->kex->state = S_AUTH; return 0; } // EXPECT: object-state
static int h5(int t, unsigned s, struct conn *c) { if (c->kex->state != S_AUTH) return -1; return apply(c); }
static int h6(int t, unsigned s, struct conn *c) { return apply(c); } // EXPECT: object-state
static int h7(int t, unsigned s, struct conn *c) { printf("ping\n"); return 0; }
void setup(void) { reg(1,h1); reg(2,h2); reg(3,h3); reg(4,h4); reg(5,h5); reg(6,h6); reg(7,h7); }
int loop(struct conn *c) { int t; while (read(c->fd, &t, 1) == 1) { if (t < 0 || t > 31 || !tab[t]) return -1; if (tab[t](t, 0, c) < 0) return -1; } return 0; }
