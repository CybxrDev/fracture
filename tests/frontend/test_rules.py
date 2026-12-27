"""One class per lowering rule in docs/fir.md: C in, FIR facts out."""
import unittest

from support import Unit


class Rule1ControlFlow(unittest.TestCase):
    def test_short_circuit_becomes_branches(self):
        u = Unit("int g(int); int f(int a, int b) { if (a && g(b)) return 1; return 2; }")
        self.assertEqual(u.text(), """\
0:
  if a then 1 else 3
1:
  %1 = g(b)
  if %1 then 2 else 3
2:
  return 1
3:
  return 2""")

    def test_logical_value_is_merged_in_a_temp(self):
        u = Unit("int f(int a, int b) { int x = a || b > 2; return x; }")
        self.assertEqual(u.text(), """\
0:
  if a then 1 else 2
1:
  %1 = 1
  goto 3
2:
  %1 = (b > 2)
  goto 3
3:
  x = %1
  return x""")

    def test_conditional_value_is_merged_in_a_temp(self):
        u = Unit("int f(int a, int b) { return a ? b : 7; }")
        self.assertEqual(u.lines(), ["if a then 1 else 2", "%1 = b", "goto 3", "%1 = 7", "goto 3", "return %1"])

    def test_gnu_conditional_evaluates_common_once(self):
        u = Unit("int g(void); int f(void) { return g() ?: 7; }")
        self.assertEqual(u.lines(), ["%1 = g()", "if %1 then 1 else 2", "%2 = %1", "goto 3", "%2 = 7", "goto 3", "return %2"])

    def test_switch_with_fallthrough_range_and_default(self):
        u = Unit("""int f(int c) { int r = 0; switch (c) {
            case 1: r = 1; case 'a' ... 'c': r += 2; break; case -1: return 9; default: r = 5; } return r; }""")
        self.assertEqual(u.text(), """\
0:
  r = 0
  switch c [1..1: 1, 97..99: 2, -1..-1: 3] default 4
1:
  r = 1
  goto 2
2:
  r = (r + 2)
  goto 5
3:
  return 9
4:
  r = 5
  goto 5
5:
  return r""")

    def test_loops_and_goto(self):
        u = Unit("int f(int n) { again: while (n) { n--; if (n == 3) goto again; } for (;;) n++; }")
        self.assertIn("if n then", u.text())
        self.assertNotIn("return", u.text())

    def test_constant_conditions_do_not_branch(self):
        u = Unit("int f(int n) { do { n++; } while (0); while (1) if (n++ > 5) break; if (0) n = 99; return n; }")
        self.assertEqual(sum(x.startswith("if") for x in u.lines()), 1)
        self.assertNotIn("99", u.text())

    def test_computed_goto_reaches_every_label(self):
        u = Unit("int f(int x) { void *l[] = {&&a, &&b}; goto *l[x]; a: return 1; b: return 2; }")
        self.assertIn("return 1", u.lines())
        self.assertIn("return 2", u.lines())

    def test_falling_off_the_end_returns(self):
        self.assertEqual(Unit("void f(int a) { if (a) a = 1; }").lines()[-1], "return")

    def test_cleanup_runs_after_the_return_value(self):
        u = Unit("void c(int *); int f(void) { __attribute__((cleanup(c))) int x = 1; return x; }")
        self.assertEqual(u.lines(), ["x = 1", "%1 = x", "c(&x)", "return %1"])


class Rule2Calls(unittest.TestCase):
    def test_nested_calls_in_order_into_temps(self):
        u = Unit("int g(int); int h(int, int); int f(int a) { return h(g(a), g(1)) + 1; }")
        self.assertEqual(u.lines(), ["%1 = g(a)", "%2 = g(1)", "%3 = h(%1, %2)", "return (%3 + 1)"])

    def test_direct_assignment_and_initialiser(self):
        u = Unit("""#include <stdlib.h>
            struct s { char *p; }; void f(struct s *s, int n) { char *q = malloc(4); s->p = (char *)malloc(1); }""")
        self.assertEqual(u.lines()[:2], ["q = malloc(4)", "s->p = malloc(1)"])

    def test_narrowed_result_goes_through_a_temp(self):
        u = Unit("int g(void); void f(void) { char c = g(); unsigned u; u = g(); }")
        self.assertEqual(u.lines()[:2], ["%1 = g()", "c = <char>%1"])
        self.assertIn("u = <unsigned int>%2", u.lines())

    def test_call_in_condition(self):
        u = Unit("char *g(void); int f(void) { char *p; if ((p = g()) == 0) return 1; if (!g()) return 2; return 3; }")
        self.assertEqual(u.lines()[1:3], ["p = g()", "if (p == null) then 1 else 2"])
        self.assertIn("if !%1 then 3 else 4", u.lines())

    def test_ignored_result_still_has_a_temp(self):
        self.assertEqual(Unit("int g(void); void f(void) { g(); }").lines()[0], "%1 = g()")

    def test_indirect_calls(self):
        u = Unit("""struct ops { int (*go)(int); }; int g(int);
            void f(struct ops *o, int (*fp)(int)) { o->go(1); fp(2); (*fp)(3); (&g)(4); }""")
        self.assertEqual(u.lines()[:4], ["%1 = [o->go](1)", "%2 = [fp](2)", "%3 = [fp](3)", "%4 = g(4)"])

    def test_unevaluated_operands_make_no_calls(self):
        u = Unit("int g(void); int f(int x) { return sizeof(g()) + __builtin_constant_p(g()) + _Generic(g(), int: x, default: g()); }")
        self.assertEqual([s for s in u.stmts() if s["op"] == "call"], [])

    def test_transparent_union_argument(self):
        u = Unit("""typedef union { int *i; void *v; } arg __attribute__((transparent_union));
            int g(arg); void f(int *p) { g(p); }""")
        self.assertEqual(u.lines()[0], "%1 = g(p)")

    def test_atomics_are_calls(self):
        u = Unit("""#include <stdatomic.h>
            void f(_Atomic int *p, int *q) { atomic_store(p, 4); __atomic_fetch_add(q, 5, __ATOMIC_RELAXED); __sync_lock_test_and_set(q, 6); }""")
        calls = [x for x in u.lines() if "(" in x]
        self.assertRegex(calls[0], r"^\w*atomic\w*\(p, 4\)$")
        self.assertRegex(calls[1], r"^%1 = \w*atomic\w*\(q, 5\)$")
        self.assertEqual(calls[2], "%2 = __sync_lock_test_and_set(q, 6)")


class Rule3SideEffects(unittest.TestCase):
    def test_postfix_value_is_the_old_one(self):
        u = Unit("char f(char *s) { char c; c = *s++; return c; }")
        self.assertEqual(u.lines()[1:4], ["%1 = s", "s = (s + 1)", "c = *%1"])

    def test_unused_postfix_needs_no_temp(self):
        self.assertEqual(Unit("void f(int x) { x++; }").lines(), ["x = (x + 1)", "return"])

    def test_prefix_value_is_the_lvalue(self):
        self.assertEqual(Unit("int f(int x) { return ++x; }").lines(), ["x = (x + 1)", "return x"])

    def test_compound_and_nested_assignment(self):
        u = Unit("void f(int a, int b, int c, unsigned char d) { a = b = c; a -= b; d += a; }")
        self.assertEqual(u.lines()[:4], ["b = c", "a = b", "a = (a - b)", "d = <unsigned char>(<int>d + a)"])


class Rule4Conditions(unittest.TestCase):
    def cond(self, params, text, head=""):
        u = Unit(f"{head}\nint f({params}) {{ if ({text}) return 1; return 2; }}")
        return u.lines()[0]

    def test_as_written(self):
        for params, text, want in [
            ("char *p", "p", "p"), ("char *p", "!p", "!p"), ("char *p", "p != 0", "(p != null)"),
            ("char *p", "(void *)0 == p", "(null == p)"), ("int r", "r == -1", "(r == -1)"),
            ("int r", "r < 0", "(r < 0)"), ("int r", "r & 4", "(r & 4)"),
            ("char c", "c == 'a'", "(<int>c == 97)"), ("int r", "r == E", "(r == 3)"),
            ("long n", "n > 8UL", "(<unsigned long>n > 8)"),
            ("void *p", "p == (void *)-1", "(p == <void *>-1)"),
        ]:
            with self.subTest(text=text):
                self.assertEqual(self.cond(params, text, "enum { E = 1 + 2 };"), f"if {want} then 1 else 2")

    def test_likely_is_transparent(self):
        head = "#define unlikely(x) __builtin_expect(!!(x), 0)"
        self.assertEqual(self.cond("int *p", "unlikely(!p)", head), "if !p then 1 else 2")
        self.assertEqual(self.cond("int *p", "unlikely(p)", head), "if p then 1 else 2")

    def test_logic_inside_likely_is_branched_directly(self):
        u = Unit("""#define unlikely(x) __builtin_expect(!!(x), 0)
            int f(int *p, int n) { if (unlikely(!p || n < 0)) return 1; return *p; }""")
        self.assertEqual(u.lines(), ["if !p then 2 else 1", "if (n < 0) then 2 else 3", "return 1", "return *p"])

    def test_assert_guards_what_follows(self):
        u = Unit("#include <assert.h>\nint f(int *p) { assert(p && *p); return *p; }")
        self.assertRegex(u.text(), r"(?m)^  if !?p then")
        self.assertEqual(u.lines().count("unreachable"), 1)

    def test_wrapping_constants(self):
        u = Unit("unsigned long f(void) { return (unsigned long)-1; } unsigned g(void) { return -1; }")
        self.assertEqual(u.lines("f"), ["return -1"])
        self.assertEqual(u.lines("g"), ["return 4294967295"])


class Rule5PointerForms(unittest.TestCase):
    def test_shapes(self):
        u = Unit("""struct in { int v[3]; }; struct s { struct in *p; struct in e; };
            int g(int *); int f(struct s *s, struct s t, int i, int *a) {
              i = s->p->v[i]; i = t.e.v[1]; i = *a; i = a[i]; i = *(a + 1); a = &a[2]; g(t.e.v); return (*s).e.v[0]; }""")
        self.assertEqual(u.lines(), [
            "i = s->p->v[i]", "i = t.e.v[1]", "i = *a", "i = a[i]", "i = *(a + 1)", "a = &a[2]",
            "%1 = g(t.e.v)", "return s->e.v[0]"])
        first = u.stmts()[0]["src"]
        self.assertEqual((first["k"], first["base"]["k"], first["base"]["record"], first["base"]["base"]["k"]),
                         ("index", "field", "in", "deref"))

    def test_anonymous_members_belong_to_the_named_record(self):
        u = Unit("struct s { int a; union { int b; struct { int c; }; }; }; int f(struct s *s) { return s->c + s->b; }")
        self.assertEqual(u.lines(), ["return (s->c + s->b)"])
        self.assertEqual([f["name"] for f in u.named("records")["s"]["fields"]], ["a", "b", "c"])


class Rule6Initialisers(unittest.TestCase):
    def test_elements(self):
        u = Unit("""struct p { int x, y; }; struct s { int k; struct p at; char n[4]; };
            void f(int a) { struct s s = {.at = {.y = a}, .n = "hi"}; int v[5] = {1, [3] = 4}; char t[] = "abc"; struct s u = s; }""")
        self.assertEqual(u.lines(), ['s.at.y = a', 's.n = "hi"', "v[0] = 1", "v[3] = 4", 't = "abc"', "u = s", "return"])

    def test_compound_literal(self):
        u = Unit("struct p { int x, y; }; void f(struct p *p) { *p = (struct p){.y = 2}; }")
        self.assertEqual(u.lines()[:2], ["compound#1.y = 2", "*p = compound#1"])

    def test_uninitialised_and_static_locals(self):
        u = Unit("void f(void) { int x; static int n = 3; static const int k = 4; n++; }")
        self.assertEqual(u.lines()[:3], ["uninit x", "k = 4", "n = (n + 1)"])
        self.assertEqual([v["static"] for v in u.function()["locals"]], [False, True, True])

    def test_function_pointer_tables(self):
        u = Unit("""#include <stdlib.h>
            struct ops { void *(*get)(size_t); struct { void (*put)(void *); }; int n; };
            static void mine(void *p) {} void other(void *);
            struct ops o = {.get = malloc, .put = mine}; struct ops t[] = {{0, {free}}, {.put = other}};
            void (*list[])(void *) = {mine, &free}; const struct ops *ref = &(const struct ops){.put = mine};""")
        def held(name):
            return [(i.get("record"), i.get("field"), i["func"].rsplit("::")[-1])
                    for i in u.named("globals")[name]["init_funcs"]]
        self.assertEqual(held("o"), [("ops", "get", "malloc"), ("ops", "put", "mine")])
        self.assertEqual(held("t"), [("ops", "put", "free"), ("ops", "put", "other")])
        self.assertEqual(held("list"), [(None, None, "mine"), (None, None, "free")])
        self.assertEqual(held("ref"), [("ops", "put", "mine")])


class Rule7NoReturn(unittest.TestCase):
    def test_attribute_and_builtin(self):
        u = Unit("""#include <stdlib.h>
            void die(int) __attribute__((noreturn)); void (*hook)(void) __attribute__((noreturn));
            int f(int a) { if (a == 1) die(a); if (a == 2) exit(1); if (a == 3) hook(); if (a == 4) __builtin_unreachable(); return a; }""")
        self.assertEqual(u.lines().count("unreachable"), 4)
        self.assertIn("noreturn", u.named("decls")["die"]["attrs"])


class Rule11Builtins(unittest.TestCase):
    def test_fortified_functions_look_plain(self):
        u = Unit("""typedef __SIZE_TYPE__ size_t;
            void f(char *d, const char *s, size_t n) {
              __builtin___memcpy_chk(d, s, n, __builtin_object_size(d, 0));
              __builtin___snprintf_chk(d, n, 0, __builtin_object_size(d, 1), "%s", s);
              __builtin___sprintf_chk(d, 0, 9, "%d", 1); __builtin___strcpy_chk(d, s, 9); __builtin_free(d); }""")
        self.assertEqual(u.lines()[:5], [
            "%1 = memcpy(d, s, n)", '%2 = snprintf(d, n, "%s", s)', '%3 = sprintf(d, "%d", 1)',
            "%4 = strcpy(d, s)", "free(d)"])
        self.assertEqual(len(u.named("decls")["memcpy"]["params"]), 3)

    def test_through_system_headers(self):
        u = Unit("#include <string.h>\nvoid f(char *d, char *s) { char b[8]; memcpy(b, s, 8); strcpy(d, b); }",
                 "-O2", "-D_FORTIFY_SOURCE=2")
        self.assertIn("%1 = memcpy(b, s, 8)", u.lines())
        self.assertIn("%2 = strcpy(d, b)", u.lines())


class Names(unittest.TestCase):
    def test_shadowed_names_are_renamed(self):
        u = Unit("int f(int x) { { int x = 1; { int x = 2; x++; } x++; } return x; }")
        self.assertEqual(u.lines(), ["x#2 = 1", "x#3 = 2", "x#3 = (x#3 + 1)", "x#2 = (x#2 + 1)", "return x"])
        self.assertEqual([v["name"] for v in u.function()["locals"]], ["x#2", "x#3"])

    def test_linkage_decides_ids(self):
        u = Unit("static int s; int e; extern int x; static int g(void) { return s; } int f(void) { return g() + e + x; }")
        ids = {f["name"]: (f["id"], f["internal"]) for f in u.json["functions"]}
        self.assertEqual(ids, {"g": (u.path + "::g", True), "f": ("f", False)})
        self.assertEqual({g["id"] for g in u.json["globals"]}, {u.path + "::s", "e", "x"})
        self.assertEqual(u.stmts()[0]["callee"]["func"], u.path + "::g")

    def test_types(self):
        u = Unit("""typedef struct { unsigned f : 3; } anon; volatile int v; _Atomic int a; int *p[4]; anon r; _Bool b; unsigned char c;
            void (*fp)(int); double d;""")
        ty = {n: g["ty"] for n, g in u.named("globals").items()}
        self.assertTrue(ty["v"]["volatile"])
        self.assertTrue(ty["a"]["atomic"])
        self.assertEqual((ty["p"]["kind"], ty["p"]["len"], ty["p"]["elem"]["kind"]), ("array", 4, "ptr"))
        self.assertEqual(ty["r"], {"s": "anon", "kind": "record", "record": "anon"})
        self.assertEqual(u.named("records")["anon"]["fields"][0]["ty"]["bits"], 3)
        self.assertEqual((ty["b"]["bits"], ty["c"]["bits"], ty["c"]["signed"]), (1, 8, False))
        self.assertEqual((ty["fp"]["elem"]["kind"], ty["d"]["kind"]), ("func", "float"))


class Other(unittest.TestCase):
    def test_varargs_and_asm(self):
        u = Unit("""#include <stdarg.h>
            int f(int n, ...) { va_list ap; va_start(ap, n); n = va_arg(ap, int); va_end(ap); asm("nop" : "=r"(n)); return n; }""")
        self.assertEqual(u.lines()[1:7], ["va_start(ap, n)", "%1 = opaque", "n = %1", "va_end(ap)", "opaque", "n = opaque"])
        self.assertTrue(u.function()["variadic"])

    def test_deep_expressions_stay_shallow(self):
        def depth(x):
            kids = x.values() if isinstance(x, dict) else x if isinstance(x, list) else ()
            return 1 + max(map(depth, kids), default=0)
        chains = {
            "sum": "int f(int a) { return " + "+".join(["a"] * 600) + "; }",
            "arrows": "struct s { struct s *n; int v; }; int f(struct s *p) { return p" + "->n" * 600 + "->v; }",
            "stored": "struct s { struct s *n; int v; }; void f(struct s *p) { p" + "->n" * 600 + "->v = 1; }",
            "address": "struct s { struct s *n; int v; }; int *f(struct s *p) { return &p" + "->n" * 600 + "->v; }",
            "tested": "struct s { struct s *n; }; int f(struct s *p) { if (p" + "->n" * 600 + ") return 1; return 0; }",
            "stars": "typedef void *v; int f(v p) { return *(int *)" + "*(v *)" * 200 + "p; }",
            "indexes": "struct s { struct s *n; int v; }; int f(struct s *p) { return p" + "[1].n" * 200 + "->v; }",
            "bases": "int f(int *a) { return " + "a[" * 200 + "0" + "]" * 200 + "; }",
            "members": "struct s0 { int v; }; "
                + " ".join(f"struct s{i} {{ struct s{i - 1} m[1]; }};" for i in range(1, 121))
                + " void f(struct s120 *p) { p" + "->m[0]" + ".m[0]" * 119 + ".v = 1; }",
        }
        for name, source in chains.items():
            with self.subTest(name):
                u = Unit(source)
                self.assertEqual(u.json["diagnostics"], [])
                self.assertLess(depth(u.json), 100)

    def test_a_split_place_is_still_the_same_place(self):
        u = Unit("struct s { struct s *n; int v; }; void f(struct s *p) { p" + "->n" * 30 + "->v = 1; }")
        first, second = u.lines()[:2]
        self.assertEqual((first[:8], first.count("->n")), ("%1 = p->", 20))
        self.assertEqual((second.count("->n"), second[-7:]), (10, "->v = 1"))


if __name__ == "__main__":
    unittest.main()
