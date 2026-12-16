"""Renders FIR as compact text, so tests can state facts the way C reads."""
import json


def expr(e):
    k = e["k"]
    if k == "int":
        return str(e["v"])
    if k == "float":
        return f"{float(e['v'])}f"
    if k == "str":
        return json.dumps(e["v"])
    if k == "null":
        return "null"
    if k == "var":
        return ("@" if e["scope"] == "global" else "") + e["name"].rsplit("/", 1)[-1]
    if k == "func":
        return "&&" + e["id"].rsplit("/", 1)[-1]
    if k == "deref":
        return f"*{expr(e['e'])}"
    if k == "field":
        base = e["base"]
        if base["k"] == "deref":
            return f"{expr(base['e'])}->{e['name']}"
        return f"{expr(base)}.{e['name']}"
    if k == "index":
        return f"{expr(e['base'])}[{expr(e['idx'])}]"
    if k == "addr":
        return f"&{expr(e['e'])}"
    if k == "un":
        return f"{e['op']}{expr(e['e'])}"
    if k == "bin":
        return f"({expr(e['l'])} {e['op']} {expr(e['r'])})"
    if k == "cast":
        return f"<{e['ty']['s']}>{expr(e['e'])}"
    if k == "sizeof":
        return f"{e['text']}:{e['v']}"
    if k == "opaque":
        return "opaque"
    raise AssertionError(f"unknown expression kind {k}")


def stmt(s):
    op = s["op"]
    if op == "assign":
        return f"{expr(s['dst'])} = {expr(s['src'])}"
    if op == "call":
        callee = s["callee"]
        name = callee["func"].rsplit("/", 1)[-1] if callee["k"] == "direct" else f"[{expr(callee['expr'])}]"
        dst = f"{expr(s['dst'])} = " if s.get("dst") else ""
        return f"{dst}{name}({', '.join(expr(a) for a in s['args'])})"
    if op == "uninit":
        return f"uninit {s['var']}"
    if op == "opaque":
        return "opaque"
    raise AssertionError(f"unknown statement {op}")


def term(t):
    op = t["op"]
    if op == "goto":
        return f"goto {t['to']}"
    if op == "branch":
        return f"if {expr(t['cond'])} then {t['then']} else {t['els']}"
    if op == "switch":
        cases = ", ".join(f"{c['lo']}..{c['hi']}: {c['to']}" for c in t["cases"])
        return f"switch {expr(t['value'])} [{cases}] default {t['default']}"
    if op == "return":
        return "return" + (f" {expr(t['value'])}" if t.get("value") else "")
    if op == "unreachable":
        return "unreachable"
    raise AssertionError(f"unknown terminator {op}")


def function(f):
    lines = []
    for b in f["blocks"]:
        lines.append(f"{b['id']}:")
        lines += [f"  {stmt(s)}" for s in b["stmts"]]
        lines.append(f"  {term(b['term'])}")
    return "\n".join(lines)


if __name__ == "__main__":
    import sys
    for path in sys.argv[1:]:
        unit = json.load(open(path))
        for f in unit["functions"]:
            print(f"{f['name']}({', '.join(p['name'] for p in f['params'])})\n{function(f)}\n")
        for d in unit["diagnostics"]:
            print("!", d)
