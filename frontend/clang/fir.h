// In-memory FIR. Mirrors src/ir/mod.rs; the lowering rules are in docs/fir.md.
#pragma once

#include "llvm/Support/raw_ostream.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace fir {

struct Loc {
  std::shared_ptr<const std::string> file;
  unsigned line = 0, col = 0;
  std::string macro;
};

enum class TyKind { Void, Int, Float, Ptr, Array, Record, Func, Other };

struct Ty;
using TyP = std::shared_ptr<const Ty>;
struct Ty {
  std::string s;
  TyKind kind = TyKind::Other;
  std::optional<unsigned> bits;
  std::optional<bool> isSigned;
  TyP elem;
  std::optional<uint64_t> len;
  std::string record;
  bool isVolatile = false, isAtomic = false;
};

enum class Scope { Local, Param, Global };

struct Expr;
using ExprP = std::shared_ptr<const Expr>;
struct Expr {
  enum Kind {
    Int, Float, Str, Null, Var, Temp, Func, Deref, Field, Index, Addr, Un, Bin,
    Cast, Sizeof, Opaque
  };
  Kind kind;
  int64_t i = 0;       // Int; Sizeof value; Temp id
  double f = 0;        // Float
  std::string s;       // Str, name, operator, text
  std::string record;  // Field
  Scope scope = Scope::Local;
  ExprP a, b;
  TyP ty;
  unsigned depth = 1;
  explicit Expr(Kind k) : kind(k) {}
};

ExprP mkInt(int64_t v);
ExprP mkFloat(double v);
ExprP mkStr(std::string v);
ExprP mkNull();
ExprP mkVar(Scope scope, std::string name);
ExprP mkTemp(int id);
ExprP mkFunc(std::string id);
ExprP mkDeref(ExprP e);  // *&x is x
ExprP mkAddr(ExprP e);   // &*p is p, &f is f
ExprP mkField(ExprP base, std::string record, std::string name);
ExprP mkIndex(ExprP base, ExprP idx);
ExprP mkUn(std::string op, ExprP e);
ExprP mkBin(std::string op, ExprP l, ExprP r);
ExprP mkCast(TyP ty, ExprP e);
ExprP mkSizeof(uint64_t v, std::string text);
ExprP mkOpaque(std::string text);

struct Stmt {
  enum Op { Assign, Call, Uninit, Opaque };
  Loc loc;
  Op op = Assign;
  ExprP dst, src;
  std::string func;  // direct callee
  ExprP callee;      // indirect callee
  std::vector<ExprP> args;
  std::string text;  // Uninit variable, Opaque text

  // For simplify(), not part of the output.
  bool droppable = false;  // delete if the temp in dst is never read
  bool merge = false;      // dst merges ?:, && or || values
  ExprP raw;               // merge value as it would appear in a condition
};

struct Case { int64_t lo, hi; unsigned to; };

struct Term {
  enum Op { Goto, Branch, Switch, Return, Unreachable };
  Loc loc;
  Op op = Unreachable;
  ExprP value;            // condition, switch value or return value
  unsigned to = 0;        // goto target, true target, switch default
  unsigned els = 0;
  std::vector<Case> cases;
};

struct Block {
  std::vector<Stmt> stmts;
  Term term;
};

struct Var { std::string name; TyP ty; bool isStatic = false; };

struct Function {
  std::string id, name;
  bool internal = false;
  Loc loc;
  unsigned endLine = 0;
  std::vector<Var> params, locals;
  TyP ret;
  bool variadic = false;
  std::vector<std::string> attrs;
  unsigned entry = 0;
  std::vector<Block> blocks;
};

struct FnDecl {
  std::string name;
  TyP ret;
  std::vector<TyP> params;
  bool variadic = false;
  std::vector<std::string> attrs;
};

struct InitFunc { std::string record, field, func; };

struct Global {
  std::string id, name;
  TyP ty;
  Loc loc;
  bool isExtern = false;
  std::vector<InitFunc> initFuncs;
};

struct Field { std::string name; TyP ty; };
struct Record { std::string name; std::vector<Field> fields; };

struct Unit {
  std::string file;
  std::vector<Function> functions;
  std::vector<FnDecl> decls;
  std::vector<Global> globals;
  std::vector<Record> records;
  std::vector<std::string> diagnostics;
};

void write(const Unit &unit, llvm::raw_ostream &os);

/// Drops double negation, which does not change truth value.
ExprP simplifyCondition(ExprP e);

/// Threads merged values straight into the branches that test them, removes
/// unused temps and empty blocks, and numbers blocks and temps in flow order.
void simplify(Function &fn);

}  // namespace fir
