"""Executes FIR. Used to check that lowering preserves what C actually does:
the same functions are compiled, run natively, and must give the same answers.

Covers what tests/frontend/inputs/exec.c uses: integers, pointers into arrays
and variables, records, direct and indirect calls. Not a general C machine.
"""
import copy


class Ptr:
    """Points at container[key]; a container is a frame, record or array."""

    def __init__(self, box, key):
        self.box, self.key = box, key

    def __eq__(self, other):
        return isinstance(other, Ptr) and self.box is other.box and self.key == other.key

    __hash__ = None


def wrap(v, ty):
    if ty["kind"] != "int" or not isinstance(v, int):
        return v
    bits = ty["bits"]
    v &= (1 << bits) - 1
    return v - (1 << bits) if ty["signed"] and v >> (bits - 1) else v


class Machine:
    def __init__(self, unit, max_steps=100000):
        self.functions = {f["id"]: f for f in unit["functions"]}
        self.records = {r["name"]: r for r in unit["records"]}
        self.steps = max_steps
        self.globals = {g["id"]: self.zero(g["ty"]) for g in unit["globals"]}

    def zero(self, ty):
        if ty["kind"] == "array":
            return [self.zero(ty["elem"]) for _ in range(ty["len"])]
        if ty["kind"] == "record":
            return {f["name"]: self.zero(f["ty"]) for f in self.records[ty["record"]]["fields"]}
        return None if ty["kind"] == "ptr" else 0

    def call(self, fid, args):
        fn = self.functions[fid]
        frame, types = {}, {}
        for v in fn["locals"]:
            frame[v["name"]], types[v["name"]] = self.zero(v["ty"]), v["ty"]
        for v, a in zip(fn["params"], args):
            frame[v["name"]], types[v["name"]] = wrap(copy_record(a), v["ty"]), v["ty"]
        at = fn["entry"]
        while True:
            self.steps -= 1
            assert self.steps > 0, f"{fn['name']} does not terminate"
            block = fn["blocks"][at]
            for s in block["stmts"]:
                self.stmt(s, frame, types)
            t = block["term"]
            if t["op"] == "goto":
                at = t["to"]
            elif t["op"] == "branch":
                at = t["then"] if truth(self.eval(t["cond"], frame)) else t["els"]
            elif t["op"] == "switch":
                v = self.eval(t["value"], frame)
                at = next((c["to"] for c in t["cases"] if c["lo"] <= v <= c["hi"]), t["default"])
            elif t["op"] == "return":
                return wrap(self.eval(t["value"], frame), fn["ret"]) if t.get("value") else None
            else:
                raise AssertionError(f"{fn['name']} reached an unreachable terminator")

    def stmt(self, s, frame, types):
        if s["op"] == "uninit":
            return
        if s["op"] == "assign":
            value = self.eval(s["src"], frame)
        elif s["op"] == "call":
            c = s["callee"]
            target = c["func"] if c["k"] == "direct" else self.eval(c["expr"], frame)
            value = self.call(target, [self.eval(a, frame) for a in s["args"]])
        else:
            raise AssertionError(f"cannot run {s}")
        if s.get("dst"):
            box, key = self.place(s["dst"], frame)
            if box is frame and key in types:
                value = wrap(value, types[key])
            box[key] = copy_record(value)

    def place(self, e, frame):
        k = e["k"]
        if k == "var":
            return (self.globals if e["scope"] == "global" else frame), e["name"]
        if k == "deref":
            p = pointer(self.eval(e["e"], frame))
            return p.box, p.key
        if k == "field":
            box, key = self.place(e["base"], frame)
            return box[key], e["name"]
        if k == "index":
            p = pointer(self.eval(e["base"], frame))
            return p.box, p.key + self.eval(e["idx"], frame)
        raise AssertionError(f"not an lvalue: {k}")

    def eval(self, e, frame):
        k = e["k"]
        if k in ("int", "sizeof"):
            return e["v"]
        if k == "null":
            return None
        if k == "func":
            return e["id"]
        if k in ("var", "deref", "field", "index"):
            box, key = self.place(e, frame)
            return box[key]
        if k == "addr":
            return Ptr(*self.place(e["e"], frame))
        if k == "cast":
            return wrap(self.eval(e["e"], frame), e["ty"])
        if k == "un":
            v = self.eval(e["e"], frame)
            return int(not truth(v)) if e["op"] == "!" else -v if e["op"] == "-" else ~v
        if k == "bin":
            return binary(e["op"], self.eval(e["l"], frame), self.eval(e["r"], frame))
        raise AssertionError(f"cannot evaluate {k}")


def truth(v):
    return v is not None and v != 0


def copy_record(v):
    return copy.deepcopy(v) if isinstance(v, dict) else v


def pointer(v):
    return Ptr(v, 0) if isinstance(v, list) else v


def binary(op, l, r):
    l, r = pointer(l), pointer(r)
    if op in ("==", "!="):
        return int((l == r) == (op == "=="))
    if isinstance(l, Ptr) and isinstance(r, Ptr):
        assert l.box is r.box
        l, r = l.key, r.key
    elif isinstance(l, Ptr):
        return Ptr(l.box, l.key + r if op == "+" else l.key - r)
    elif isinstance(r, Ptr):
        return Ptr(r.box, r.key + l)
    if op in "/%":
        q = abs(l) // abs(r) * (1 if (l < 0) == (r < 0) else -1)
        return q if op == "/" else l - q * r
    return int({
        "+": lambda: l + r, "-": lambda: l - r, "*": lambda: l * r,
        "&": lambda: l & r, "|": lambda: l | r, "^": lambda: l ^ r,
        "<<": lambda: l << r, ">>": lambda: l >> r,
        "<": lambda: l < r, ">": lambda: l > r, "<=": lambda: l <= r, ">=": lambda: l >= r,
    }[op]())
