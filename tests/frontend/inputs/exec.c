/* Each run_* takes three small ints and returns one. test_execution.py compares
 * the native result with the result of executing the FIR. `trace` records the
 * order of calls, so a wrong evaluation order changes the answer. */
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)
#define MAX(a, b) ({ __typeof__(a) _a = (a); __typeof__(b) _b = (b); _a > _b ? _a : _b; })

struct point { int x, y; };
struct shape { int kind; union { int radius; }; struct { int width; }; struct point at; int (*area)(int); int tags[4]; };

static int trace;
static int note(int v) { trace = (trace * 7 + v) % 100003; return v; }
static int done(int v) { int t = trace; trace = 0; return v * 1000 + t % 1000; }
static int twice(int v) { return v * 2; }
static int square(int v) { return v * v; }
static void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static void leave(int *p) { note(*p + 50); *p = -1; }

int run_and_value(int a, int b, int c) { int x = note(a) && note(b); return done(x + (note(c) && a)); }
int run_or_value(int a, int b, int c) { int x = (note(a) || note(b)) + (b || c); return done(x); }
int run_nested_logic(int a, int b, int c) {
  int x = (note(a) && note(b)) || (note(c) && !(a || b));
  int y = !(a && (b || note(c)));
  return done(x * 2 + y);
}
int run_if_logic(int a, int b, int c) {
  if ((note(a) || note(b)) && !(note(c) && a)) return done(1);
  if (a > 0 && (b > 0 || c > 0) && a != b) return done(2);
  return done(3);
}
int run_unlikely(int a, int b, int c) {
  if (unlikely(note(a) > 2 || !note(b))) return done(1);
  if (likely(!(a && b) || note(c) == 1)) return done(2);
  if (!unlikely(a == c)) return done(4);
  return done(3);
}
int run_ternary(int a, int b, int c) {
  int x = a > b ? note(a) : c ? note(c) : note(b);
  int y = (a ? b : c) ? 5 : 6;
  a > 1 ? note(8) : note(9);
  if (a ? b : c) x += 3;
  if (!(b ? a > 1 : c > 1)) x += 100;
  return done(x + y);
}
int run_elvis(int a, int b, int c) {
  int x = note(a) ?: note(b);
  int y = (a - 1) ?: (c ?: 9);
  if (note(c) ?: b) y++;
  return done(x * 10 + y);
}
int run_logic_in_ternary(int a, int b, int c) {
  int x = a && b ? note(1) : a || c ? note(2) : note(3);
  int y = a ? (b && note(c)) : (b || note(c));
  int z = c && (a ? note(b) : note(4)) && b;
  return done(x * 9 + y * 3 + z);
}
int run_incdec(int a, int b, int c) {
  int v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, i = 0, *p = v;
  int x = i++ + v[3];
  v[i++] = a; v[++i] = b;
  *p++ = c; *++p = 40; (*p)++; ++*p;
  int y = --*p, z = (*p)--;
  p += 2; p -= 1;
  int w = i--;
  return done(x + y * 2 + z + *p + v[0] + v[1] + v[3] + w + i + (int)(p - v));
}
int run_assign_value(int a, int b, int c) {
  int x, y, z;
  x = y = z = note(a);
  if ((x = note(b)) > 1) y = (z += x, z * 2);
  while ((c = c - 1) > 0) x += c;
  signed char n = 0;
  int w = (n = a * 100);
  y -= 2;
  return done(x + y + z + w % 50);
}
int run_compound(int a, int b, int c) {
  int v[4] = {a, b, c, 1}, i = 0;
  v[i++] += note(5); v[i] *= 3; v[i++] -= note(v[0]);
  unsigned char u = 250; u += a + 5; u >>= 1; u |= 64; u ^= b;
  unsigned big = 1; big -= 2;
  return done(v[0] + v[1] * 3 + v[2] + i + u + (big > 5) + (int)(big % 7));
}
int run_loops(int a, int b, int c) {
  int s = 0;
  for (int i = 0, j = 5; i < 6 && j; i++, j--) { if (i == a) continue; if (j == b) break; s += note(i * j); }
  do { s++; if (s % 5 == 0) continue; s += 2; } while (s < 30 && note(c) != 9);
  while (1) { if (s-- < 10) break; if (s % 7 == 3) goto out; }
  s += 1000;
out:
  return done(s);
}
int run_switch(int a, int b, int c) {
  int s = 0;
  switch (note(a)) {
    case 0: s = 1;
    case 1: s += 2; break;
    case 2 ... 3: { int s = 5; note(s); }
    default: s = b; if (c) break; s++;
    case -1: s += 40;
  }
  switch (b) { case 1: return done(s); case 2: s++; }
  switch (c & 1) { s = 99; case 0: for (; s < 50; s++) { case 1: s += 3; } }
  return done(s);
}
int run_shadow(int a, int b, int c) {
  int x = a;
  { int x = b; x++; note(x); { int x = c; note(x); } note(x); }
  for (int x = 0; x < 2; x++) note(x);
  return done(x);
}
int run_structs(int a, int b, int c) {
  struct shape s = {.kind = a, .radius = b, .width = 4, .at = {1, c}, .area = b ? twice : square, .tags = {[1] = c, 7}};
  struct shape t = s, *p = &t;
  p->at.x = note(p->width); p->tags[2]++; t.at.y -= s.at.y;
  s = (struct shape){.at.y = note(a), .area = square};
  struct point q = c ? p->at : s.at;
  int *k = &p->tags[1]; *k += 5; k[1] = p->area(k[0]);
  return done(p->at.x + q.x * 2 + q.y + s.at.y + t.tags[1] + t.tags[2] + t.radius + (*s.area)(3) + p->kind);
}
int run_calls(int a, int b, int c) {
  int (*f[2])(int) = {twice, square};
  int v[2] = {a, b};
  swap(&v[0], v + 1);
  int x = f[note(a) & 1](note(twice(square(b))));
  v[note(1)] = x;
  return done(v[0] + v[1] * 2 + (note(c), note(a)) + MAX(MAX(a, b), note(c)));
}
int run_cleanup(int a, int b, int c) {
  int r = 0;
  for (int i = 0; i < 3; i++) {
    __attribute__((cleanup(leave))) int g = i + a;
    if (i == b) continue;
    if (i == c) { __attribute__((cleanup(leave))) int h = 9; return done(g + h); }
    r += g;
  }
  __attribute__((cleanup(leave))) int last = r;
  return last;
}
int run_goto(int a, int b, int c) {
  int n = 0;
again:
  n++;
  if (n < a) goto again;
  if (b) goto end;
  n += note(c);
end:
  return done(n);
}
int run_conversions(int a, int b, int c) {
  signed char s = a * 60; unsigned char u = b - 2; short h = c * 20000;
  _Bool t = a * 256; unsigned w = a - 2;
  int x = w > 5, y = (a - 2) < (long)sizeof(int), z = s < u;
  return done(s + u + h % 100 + t * 3 + x * 5 + y * 7 + z * 11 + (signed char)(b * 90) % 10);
}
int run_stmt_expr(int a, int b, int c) {
  int x = ({ int t = note(a); if (t > 1) t = note(b); t; }) + 1;
  if (({ int k = c; k = k + 1; k > 2; }) && x) x += 10;
  return done(x);
}
struct ring { struct ring *n; int v; };
int run_long_chain(int a, int b, int c) {
  struct ring x, y, z;
  x.n = &y; y.n = &z; z.n = &x;
  x.v = a; y.v = b; z.v = c;
#define TEN(p) p->n->n->n->n->n->n->n->n->n->n
  struct ring *p = &x;
  TEN(TEN(TEN(TEN(TEN(p)))))->v += 5;
  int *q = &TEN(TEN(TEN(TEN(p))))->v;
  *q = *q * 3 + note(TEN(TEN(TEN(p)))->v);
  return done(x.v * 100 + y.v * 10 + z.v);
}
