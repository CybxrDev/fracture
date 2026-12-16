import json
import os
import pathlib
import subprocess
import tempfile

import fir_text

ROOT = pathlib.Path(__file__).resolve().parents[2]
BINARY = pathlib.Path(os.environ.get("FRACTURE_CLANG", ROOT / "build/frontend/fracture-clang"))
INPUTS = pathlib.Path(__file__).resolve().parent / "inputs"


def run(*args, cwd=None):
    return subprocess.run([str(BINARY), *map(str, args)], capture_output=True, text=True, cwd=cwd)


def outputs(result):
    return [line.split("\t") for line in result.stdout.splitlines()]


def compile_file(path, *flags):
    with tempfile.TemporaryDirectory() as out:
        result = run("--out", out, path, "--", *flags)
        assert result.returncode == 0, result.stderr
        return json.loads(pathlib.Path(outputs(result)[0][1]).read_text())


class Unit:
    """FIR of a C snippet, with lookups by plain name."""

    def __init__(self, source, *flags):
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d).resolve() / "t.c"
            path.write_text(source)
            self.path = str(path)
            self.json = compile_file(path, *flags)

    def named(self, kind):
        return {x["name"]: x for x in self.json[kind]}

    def function(self, name="f"):
        return self.named("functions")[name]

    def text(self, name="f"):
        return fir_text.function(self.function(name))

    def stmts(self, name="f"):
        return [s for b in self.function(name)["blocks"] for s in b["stmts"]]

    def lines(self, name="f"):
        """All statements and terminators, in flow order, without block ids."""
        return [x for b in self.function(name)["blocks"]
                for x in [*map(fir_text.stmt, b["stmts"]), fir_text.term(b["term"])]]
