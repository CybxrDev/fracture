/* Too few callers, or too divided, to say what the rule is. */
struct s { int on; int off; int n; char *p; };
int go(struct s *s) { return s->p[s->on + s->off]; }
int a(struct s *s) { if (!s->on) return 0; return go(s); }
int b(struct s *s) { if (!s->on) return 0; return go(s); }
int c(struct s *s) { return go(s); }

int run(struct s *s) { s->n = s->on; return s->p[1]; }
int d(struct s *s) { if (!s->on) return 0; return run(s); }
int e(struct s *s) { if (!s->on) return 0; return run(s); }
int f(struct s *s) { if (!s->on) return 0; return run(s); }
int g(struct s *s) { if (!s->on) return 0; return run(s); }
int h(struct s *s) { return run(s); }
int i(struct s *s) { s->n++; return run(s); }
int j(struct s *s) { s->n--; return run(s); }

/* The callee tests it itself: its callers need not. */
int own(struct s *s) { if (!s->off) return 0; return s->p[s->off]; }
int k(struct s *s) { if (!s->off) return 0; return own(s); }
int l(struct s *s) { if (!s->off) return 0; return own(s); }
int m(struct s *s) { if (!s->off) return 0; return own(s); }
int n(struct s *s) { if (!s->off) return 0; return own(s); }
int o(struct s *s) { return own(s); }
