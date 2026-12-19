#include <stdlib.h>
#include <unistd.h>
/* An object everybody shares, and handles that change hands. */
struct ctx { int inited; int *tab; int n; int mode; };
static struct ctx g;
void ctx_init(void) { g.tab = malloc(40); g.inited = 1; }
int look(struct ctx *c, int i) { c->n++; return c->tab[i]; }
int a(int i) { if (!g.inited) ctx_init(); return look(&g, i); }
int b(int i) { if (!g.inited) return -1; return look(&g, i); }
int c(int i) { if (!g.inited) return -1; return look(&g, i); }
int d(int i) { if (!g.inited) return -1; return look(&g, i); }
int e(int i) { if (!g.inited) return -1; return look(&g, i); }
int f(int i) { return look(&g, i); } // EXPECT: object-state
/* close via callback, conditional ownership */
struct s { int fd; int own; };
void fin(struct s *s) { if (s->own) close(s->fd); }
int use(struct s *s, char *b) { if (!s->own) return read(s->fd, b, 1); fin(s); return 0; }
int esc(struct s *s, char *b) { int fd = s->fd; s->fd = -1; close(fd); return s->fd < 0 ? 0 : read(s->fd, b, 1); }
int swap(struct s *s, struct s *t, char *b) { close(s->fd); *s = *t; return read(s->fd, b, 1); }
int outp(int *fd) { close(*fd); *fd = -1; return 0; }
int outu(char *b) { int fd = dup(0); outp(&fd); if (fd != -1) read(fd, b, 1); return close(fd); }
int outstale(int *fd) { return close(*fd); }
int outs(char *b) { int fd = dup(0); outstale(&fd); return read(fd, b, 1); } // EXPECT: object-state
int lst(struct s *v, int n) { for (int i = 0; i < n; i++) { close(v[i].fd); } return 0; }
