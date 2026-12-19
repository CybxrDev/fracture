/* The dispatcher has looked at the state for all its handlers. */
enum { A, B, C, D };
struct m { int state; int n; };
typedef int (*step)(struct m *);

static int s1(struct m *m) { m->state = B; return 0; }
static int s2(struct m *m) { m->state = C; return 0; }
static int s3(struct m *m) { if (m->n) m->state = D; return 0; }
static int s4(struct m *m) { if (m->state != D) return 0; m->state = B; return 0; }
static int s5(struct m *m) { if (m->state != C) return 0; m->state = B; return 0; }
static int s6(struct m *m) { if (m->state != B) return 0; m->state = C; return 0; }

static const step steps[] = { s1, s2, s3, s4, s5, s6 };

int run(struct m *m) { return steps[m->state](m); }
