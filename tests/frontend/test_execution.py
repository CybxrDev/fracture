"""Lowering preserves behaviour: FIR and the native binary agree."""
import itertools
import pathlib
import shutil
import subprocess
import tempfile
import unittest

import fir_run
import support

VALUES = (0, 1, 2, 3)


class Execution(unittest.TestCase):
    def test_same_results_as_native(self):
        cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        self.assertIsNotNone(cc, "a C compiler is needed")
        source = support.INPUTS / "exec.c"
        unit = support.compile_file(source)
        self.assertEqual(unit["diagnostics"], [])
        names = [f["name"] for f in unit["functions"] if f["name"].startswith("run_")]
        self.assertGreater(len(names), 15)
        calls = [(n, args) for n in names for args in itertools.product(VALUES, repeat=3)]

        with tempfile.TemporaryDirectory() as d:
            main = pathlib.Path(d) / "main.c"
            body = "".join(f'  trace = 0; printf("%d\\n", {n}({a}, {b}, {c}));\n' for n, (a, b, c) in calls)
            main.write_text(f'#include <stdio.h>\n#include "{source}"\nint main(void) {{\n{body}  return 0;\n}}\n')
            exe = pathlib.Path(d) / "a.out"
            subprocess.run([cc, "-w", "-O0", "-o", str(exe), str(main)], check=True)
            native = subprocess.run([str(exe)], capture_output=True, text=True, check=True).stdout.split()

        self.assertEqual(len(native), len(calls))
        for (name, args), want in zip(calls, native):
            with self.subTest(function=name, args=args):
                self.assertEqual(fir_run.Machine(unit).call(name, args), int(want))


if __name__ == "__main__":
    unittest.main()
