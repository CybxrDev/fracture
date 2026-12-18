#include "fir.h"
#include "llvm/Support/JSON.h"
#include <algorithm>
#include <cmath>

using llvm::json::OStream;

namespace fir {

static std::shared_ptr<Expr> mk(Expr::Kind k, ExprP a = nullptr, ExprP b = nullptr) {
  auto e = std::make_shared<Expr>(k);
  e->depth = 1 + std::max(a ? a->depth : 0, b ? b->depth : 0);
  e->a = std::move(a);
  e->b = std::move(b);
  return e;
}
static ExprP mkText(Expr::Kind k, std::string s) {
  auto e = mk(k);
  e->s = std::move(s);
  return e;
}

ExprP mkInt(int64_t v) { auto e = mk(Expr::Int); e->i = v; return e; }
ExprP mkFloat(double v) {
  if (!std::isfinite(v)) return mkOpaque("non-finite float");
  auto e = mk(Expr::Float);
  e->f = v;
  return e;
}
ExprP mkStr(std::string v) { return mkText(Expr::Str, std::move(v)); }
ExprP mkNull() { return mk(Expr::Null); }
ExprP mkVar(Scope scope, std::string name) {
  auto e = mk(Expr::Var);
  e->scope = scope;
  e->s = std::move(name);
  return e;
}
ExprP mkTemp(int id) { auto e = mk(Expr::Temp); e->i = id; return e; }
ExprP mkFunc(std::string id) { return mkText(Expr::Func, std::move(id)); }
ExprP mkDeref(ExprP e) {
  if (e->kind == Expr::Addr) return e->a;
  if (e->kind == Expr::Func) return e;
  return mk(Expr::Deref, std::move(e));
}
ExprP mkAddr(ExprP e) {
  if (e->kind == Expr::Deref) return e->a;
  if (e->kind == Expr::Func) return e;
  return mk(Expr::Addr, std::move(e));
}
ExprP mkField(ExprP base, std::string record, std::string name) {
  auto e = mk(Expr::Field, std::move(base));
  e->record = std::move(record);
  e->s = std::move(name);
  return e;
}
ExprP mkIndex(ExprP base, ExprP idx) { return mk(Expr::Index, std::move(base), std::move(idx)); }
ExprP mkUn(std::string op, ExprP x) {
  auto e = mk(Expr::Un, std::move(x));
  e->s = std::move(op);
  return e;
}
ExprP mkBin(std::string op, ExprP l, ExprP r) {
  auto e = mk(Expr::Bin, std::move(l), std::move(r));
  e->s = std::move(op);
  return e;
}
ExprP mkCast(TyP ty, ExprP x) {
  auto e = mk(Expr::Cast, std::move(x));
  e->ty = std::move(ty);
  return e;
}
ExprP mkSizeof(uint64_t v, std::string text) {
  auto e = mk(Expr::Sizeof);
  e->i = (int64_t)v;
  e->s = std::move(text);
  return e;
}
ExprP mkOpaque(std::string text) { return mkText(Expr::Opaque, std::move(text)); }

namespace {

class Writer {
  OStream J;

  void str(llvm::StringRef key, const std::string &v) {
    if (llvm::json::isUTF8(v)) J.attribute(key, v);
    else J.attribute(key, llvm::json::fixUTF8(v));
  }
  void strings(llvm::StringRef key, const std::vector<std::string> &v) {
    J.attributeArray(key, [&] { for (auto &s : v) J.value(s); });
  }
  template <class F> void object(llvm::StringRef key, F f) { J.attributeObject(key, f); }

  void loc(const Loc &l) {
    object("loc", [&] {
      str("file", l.file ? *l.file : std::string());
      J.attribute("line", (int64_t)l.line);
      J.attribute("col", (int64_t)l.col);
      if (!l.macro.empty()) str("macro", l.macro);
    });
  }

  void tyBody(const Ty &t) {
    static const char *kinds[] = {"void", "int", "float", "ptr", "array", "record", "func", "other"};
    str("s", t.s);
    J.attribute("kind", kinds[(int)t.kind]);
    if (t.bits) J.attribute("bits", (int64_t)*t.bits);
    if (t.isSigned) J.attribute("signed", *t.isSigned);
    if (t.elem) ty("elem", t.elem);
    if (t.len) J.attribute("len", *t.len);
    if (!t.record.empty()) str("record", t.record);
    if (t.isVolatile) J.attribute("volatile", true);
    if (t.isAtomic) J.attribute("atomic", true);
  }
  void ty(llvm::StringRef key, const TyP &t) { object(key, [&] { tyBody(*t); }); }

  void expr(llvm::StringRef key, const ExprP &e) { object(key, [&] { exprBody(*e); }); }
  void exprBody(const Expr &e) {
    auto k = [&](const char *name) { J.attribute("k", name); };
    switch (e.kind) {
    case Expr::Int: k("int"); J.attribute("v", e.i); break;
    case Expr::Float: k("float"); J.attribute("v", e.f); break;
    case Expr::Str: k("str"); str("v", e.s); break;
    case Expr::Null: k("null"); break;
    case Expr::Var: {
      static const char *scopes[] = {"local", "param", "global"};
      k("var");
      J.attribute("scope", scopes[(int)e.scope]);
      str("name", e.s);
      break;
    }
    case Expr::Temp:
      k("var");
      J.attribute("scope", "temp");
      J.attribute("name", "%" + std::to_string(e.i));
      break;
    case Expr::Func: k("func"); str("id", e.s); break;
    case Expr::Deref: k("deref"); expr("e", e.a); break;
    case Expr::Field:
      k("field");
      expr("base", e.a);
      str("record", e.record);
      str("name", e.s);
      break;
    case Expr::Index: k("index"); expr("base", e.a); expr("idx", e.b); break;
    case Expr::Addr: k("addr"); expr("e", e.a); break;
    case Expr::Un: k("un"); str("op", e.s); expr("e", e.a); break;
    case Expr::Bin: k("bin"); str("op", e.s); expr("l", e.a); expr("r", e.b); break;
    case Expr::Cast: k("cast"); ty("ty", e.ty); expr("e", e.a); break;
    case Expr::Sizeof: k("sizeof"); J.attribute("v", (uint64_t)e.i); str("text", e.s); break;
    case Expr::Opaque: k("opaque"); str("text", e.s); break;
    }
  }

  void stmt(const Stmt &s) {
    J.object([&] {
      loc(s.loc);
      switch (s.op) {
      case Stmt::Assign:
        J.attribute("op", "assign");
        expr("dst", s.dst);
        expr("src", s.src);
        break;
      case Stmt::Call:
        J.attribute("op", "call");
        if (s.dst) expr("dst", s.dst);
        object("callee", [&] {
          J.attribute("k", s.callee ? "indirect" : "direct");
          if (s.callee) expr("expr", s.callee);
          else str("func", s.func);
        });
        J.attributeArray("args", [&] {
          for (auto &a : s.args) J.object([&] { exprBody(*a); });
        });
        break;
      case Stmt::Uninit: J.attribute("op", "uninit"); str("var", s.text); break;
      case Stmt::Opaque: J.attribute("op", "opaque"); str("text", s.text); break;
      }
    });
  }

  void term(const Term &t) {
    object("term", [&] {
      loc(t.loc);
      switch (t.op) {
      case Term::Goto: J.attribute("op", "goto"); J.attribute("to", (int64_t)t.to); break;
      case Term::Branch:
        J.attribute("op", "branch");
        expr("cond", t.value);
        J.attribute("then", (int64_t)t.to);
        J.attribute("els", (int64_t)t.els);
        break;
      case Term::Switch:
        J.attribute("op", "switch");
        expr("value", t.value);
        J.attributeArray("cases", [&] {
          for (auto &c : t.cases)
            J.object([&] {
              J.attribute("lo", c.lo);
              J.attribute("hi", c.hi);
              J.attribute("to", (int64_t)c.to);
            });
        });
        J.attribute("default", (int64_t)t.to);
        break;
      case Term::Return:
        J.attribute("op", "return");
        if (t.value) expr("value", t.value);
        break;
      case Term::Unreachable: J.attribute("op", "unreachable"); break;
      }
    });
  }

  void vars(llvm::StringRef key, const std::vector<Var> &vs) {
    J.attributeArray(key, [&] {
      for (auto &v : vs)
        J.object([&] {
          str("name", v.name);
          ty("ty", v.ty);
          J.attribute("static", v.isStatic);
        });
    });
  }

  void function(const Function &f) {
    J.object([&] {
      str("id", f.id);
      str("name", f.name);
      J.attribute("internal", f.internal);
      loc(f.loc);
      J.attribute("end_line", (int64_t)f.endLine);
      vars("params", f.params);
      ty("ret", f.ret);
      J.attribute("variadic", f.variadic);
      strings("attrs", f.attrs);
      vars("locals", f.locals);
      J.attribute("entry", (int64_t)f.entry);
      J.attributeArray("blocks", [&] {
        for (size_t i = 0; i < f.blocks.size(); ++i)
          J.object([&] {
            J.attribute("id", (int64_t)i);
            J.attributeArray("stmts", [&] { for (auto &s : f.blocks[i].stmts) stmt(s); });
            term(f.blocks[i].term);
          });
      });
    });
  }

public:
  explicit Writer(llvm::raw_ostream &os) : J(os) {}

  void unit(const Unit &u) {
    J.object([&] {
      J.attribute("fir_version", 1);
      J.attribute("language", "c");
      str("file", u.file);
      J.attributeArray("functions", [&] { for (auto &f : u.functions) function(f); });
      J.attributeArray("decls", [&] {
        for (auto &d : u.decls)
          J.object([&] {
            str("name", d.name);
            ty("ret", d.ret);
            J.attributeArray("params", [&] {
              for (auto &p : d.params) J.object([&] { tyBody(*p); });
            });
            J.attribute("variadic", d.variadic);
            strings("attrs", d.attrs);
          });
      });
      J.attributeArray("globals", [&] {
        for (auto &g : u.globals)
          J.object([&] {
            str("id", g.id);
            str("name", g.name);
            ty("ty", g.ty);
            loc(g.loc);
            if (g.isExtern) J.attribute("extern", true);
            J.attributeArray("init_funcs", [&] {
              for (auto &i : g.initFuncs)
                J.object([&] {
                  if (!i.record.empty()) str("record", i.record);
                  if (!i.field.empty()) str("field", i.field);
                  str("func", i.func);
                });
            });
          });
      });
      J.attributeArray("records", [&] {
        for (auto &r : u.records)
          J.object([&] {
            str("name", r.name);
            J.attributeArray("fields", [&] {
              for (auto &f : r.fields)
                J.object([&] { str("name", f.name); ty("ty", f.ty); });
            });
          });
      });
      J.attributeArray("diagnostics", [&] {
        for (auto &d : u.diagnostics) J.value(llvm::json::fixUTF8(d));
      });
    });
  }
};

}  // namespace

void write(const Unit &unit, llvm::raw_ostream &os) {
  Writer(os).unit(unit);
  os << "\n";
}

}  // namespace fir
