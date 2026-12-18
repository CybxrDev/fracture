"""Files, flags, locations, headers and failure handling."""
import json
import os
import pathlib
import subprocess
import tempfile
import unittest

import support
from support import Unit


class Workspace(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = pathlib.Path(d.name).resolve()

    def write(self, name, text):
        p = self.dir / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        return p


class Files(Workspace):
    def test_compile_database(self):
        self.write("src/a.c", "#include <v.h>\nint f(void) { return V + D; }")
        self.write("inc/v.h", "#define V 40\n")
        entry = {"directory": str(self.dir / "src"), "file": "a.c"}
        self.write("b/compile_commands.json", json.dumps([
            {**entry, "command": "gcc -I../inc -DD=2 -fconserve-stack -Werror -c a.c -o a.o"},
            {**entry, "command": "gcc -I../inc -DD=3 -c a.c -o b.o"}]))
        r = support.run("--out", self.dir / "out", "-p", self.dir / "b", self.dir / "src/a.c")
        self.assertEqual(r.returncode, 0, r.stderr)
        rows = support.outputs(r)
        self.assertEqual([row[0] for row in rows], [str(self.dir / "src/a.c")] * 2)
        self.assertRegex(pathlib.Path(rows[0][1]).name, r"^a\.c\.[0-9a-f]+\.fir\.json$")
        units = [json.loads(pathlib.Path(o).read_text()) for _, o in rows]
        self.assertEqual([u["functions"][0]["blocks"][0]["term"]["value"]["v"] for u in units], [42, 43])
        self.assertEqual([u["diagnostics"] for u in units], [[], []])
        self.assertFalse((self.dir / "src/a.o").exists())

    def test_deterministic(self):
        p = support.INPUTS / "exec.c"
        for out in ("1", "2"):
            support.run("--out", self.dir / out, p, "--")
        (a,), (b,) = ((*(self.dir / out).iterdir(),) for out in ("1", "2"))
        self.assertEqual((a.name, a.read_bytes()), (b.name, b.read_bytes()))

    def test_errors_still_give_a_unit(self):
        u = Unit("""#include "missing.h"
            int f(int *p) { int x = nosuch; if (!p) return 1; return *p; } int g(void) { return 2; }""")
        self.assertTrue(any("missing.h" in d for d in u.json["diagnostics"]))
        self.assertTrue(any("nosuch" in d for d in u.json["diagnostics"]))
        self.assertIn("return *p", u.lines("f"))
        self.assertEqual(u.lines("g"), ["return 2"])

    def test_globals_say_whether_they_are_only_declared(self):
        u = Unit("""extern int out, unused; int tentative; static int own = 1; struct s { int *p; };
            struct s table[] = {{&out}, {&own}}; extern int late; int late = 2; int f(void) { return tentative; }""")
        self.assertEqual({n: g.get("extern", False) for n, g in u.named("globals").items()},
                         {"out": True, "tentative": False, "own": False, "table": False, "late": False})

    def test_old_c_is_accepted(self):
        u = Unit("f(p) char *p; { return g(p); }", "-std=gnu89")
        self.assertEqual(u.json["diagnostics"], [])
        self.assertEqual(Unit("int f(void) { return undeclared(1); }").json["diagnostics"], [])

    def test_exit_codes(self):
        good = self.write("g.c", "int f(void) { return 1; }")
        cxx = self.write("x.cpp", "int f() { return 1; }")
        self.assertEqual(support.run("--out", self.dir / "o", good, cxx, "--").returncode, 0)
        self.assertEqual(support.run("--out", self.dir / "o", cxx, "--").returncode, 1)
        self.assertEqual(support.run("--out", self.dir / "o", self.dir / "none.c", "--").returncode, 1)
        self.assertEqual(support.run(good).returncode, 2)


class HeadersAndLocations(Workspace):
    def test_header_functions(self):
        """Rules 8 and 9."""
        self.write("inc/h.h", "static inline int used(int x) { return x; }\nstatic inline int unused(int x) { return x; }\n")
        a = self.write("src/a.c", '#include "../inc/h.h"\n#include <stdio.h>\nint f(void) { printf("x"); return used(1); }')
        b = self.write("src/b.c", '#include "../src/../inc/h.h"\nint g(void) { return used(2); }')
        ua, ub = support.compile_file(a), support.compile_file(b)
        names = [f["name"] for f in ua["functions"]]
        self.assertEqual(names, ["used", "f"])
        self.assertEqual(ua["functions"][0]["id"], f"{self.dir}/inc/h.h::used")
        self.assertEqual(ua["functions"][0], ub["functions"][0])
        self.assertEqual([d["name"] for d in ua["decls"]], ["printf"])
        self.assertTrue(ua["decls"][0]["variadic"])

    def test_system_header_bodies_are_left_out(self):
        self.write("sys/s.h", "static inline int body(int x) { return x; }\n")
        a = self.write("a.c", "#include <s.h>\nint f(void) { return body(1); }")
        u = support.compile_file(a, "-isystem", str(self.dir / "sys"))
        self.assertEqual([f["name"] for f in u["functions"]], ["f"])
        self.assertEqual([d["name"] for d in u["decls"]], ["body"])

    def test_locations(self):
        """Rule 10."""
        u = Unit("#define INNER(p) g(p)\n#define OUTER(p) INNER(p)\nint g(int);\n\nint f(int a) {\n  OUTER(a);\n  return g(a);\n}\n")
        call, plain = u.stmts()
        self.assertEqual(call["loc"], {"file": u.path, "line": 6, "col": 3, "macro": "OUTER"})
        self.assertEqual(plain["loc"], {"file": u.path, "line": 7, "col": 10})
        self.assertEqual((u.function()["loc"]["line"], u.function()["end_line"]), (5, 8))

    def test_runs_from_anywhere_with_system_headers(self):
        a = self.write("a.c", "#include <stdio.h>\n#include <stddef.h>\n#include <signal.h>\n#include <pthread.h>\nint f(void) { return 0; }")
        r = support.run("--out", "out", "a.c", "--", cwd=self.dir)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(support.outputs(r)[0][0], str(a))
        u = json.loads((self.dir / support.outputs(r)[0][1]).read_text())
        self.assertEqual(u["diagnostics"], [])


class RustContract(Workspace):
    @unittest.skipUnless(os.environ.get("FIR_ROUNDTRIP"), "scripts/test-frontend builds the Rust reader when cargo exists")
    def test_unit_survives_the_engine_types(self):
        def normal(x):
            if isinstance(x, dict):
                return {k: normal(v) for k, v in x.items() if v is not None}
            return [normal(v) for v in x] if isinstance(x, list) else x
        misc = self.write("m.c", """#include <stdio.h>
            struct ops { int (*go)(int); volatile _Atomic int n; }; int g(int); struct ops t[2] = {{g}, {0}};
            double f(int x, ...) { static float q; const char *s = "\\xff\\n"; char b[2]; if (x) puts(s);
              asm("nop"); switch (x) { case 1: return 1.5; default: return q + t[x].go(~x) + sizeof(b); } }""")
        for path in (support.INPUTS / "exec.c", misc):
            r = support.run("--out", self.dir / "o", path, "--")
            out = support.outputs(r)[0][1]
            back = subprocess.run([os.environ["FIR_ROUNDTRIP"], out], capture_output=True, text=True)
            self.assertEqual(back.returncode, 0, back.stderr)
            self.assertEqual(normal(json.loads(back.stdout)), normal(json.loads(pathlib.Path(out).read_text())))


if __name__ == "__main__":
    unittest.main()
