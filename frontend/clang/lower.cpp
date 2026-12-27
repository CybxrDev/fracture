// Lowers a clang::CFG to FIR blocks.
//
// The CFG is built with every expression as a block element, so elements arrive
// in evaluation order. Only elements with side effects emit statements. Pure
// expressions are rebuilt from the AST where they are consumed, which is sound
// because C leaves reads unsequenced with respect to sibling side effects; what
// must be captured earlier (call results, old values of x++) goes to a temp.
#include "lower.h"
#include "clang/AST/Attr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "llvm/ADT/PostOrderIterator.h"

using namespace clang;
using fir::ExprP;

namespace {

/// Deepest expression emitted before it is split through a temp. Keeps the JSON
/// well inside serde_json's nesting limit.
constexpr unsigned MaxDepth = 40;

bool isLogical(const Expr *e) {
  const auto *b = dyn_cast<BinaryOperator>(e);
  return b && b->isLogicalOp();
}

bool isBoolConversion(const CastExpr *c) {
  switch (c->getCastKind()) {
  case CK_IntegralToBoolean:
  case CK_PointerToBoolean:
  case CK_FloatingToBoolean: return true;
  default: return false;
  }
}

/// Unwraps syntax that never changes a value.
const Expr *skipSyntax(const Expr *e) {
  for (;;) {
    if (const auto *p = dyn_cast<ParenExpr>(e)) e = p->getSubExpr();
    else if (const auto *f = dyn_cast<FullExpr>(e)) e = f->getSubExpr();
    else if (const auto *g = dyn_cast<GenericSelectionExpr>(e); g && !g->isResultDependent())
      e = g->getResultExpr();
    else if (const auto *c = dyn_cast<ChooseExpr>(e); c && !c->isConditionDependent())
      e = c->getChosenSubExpr();
    else if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_Extension)
      e = u->getSubExpr();
    else return e;
  }
}

bool isTransparentUnion(QualType t) {
  const RecordDecl *rd = t->getAsRecordDecl();
  return rd && rd->hasAttr<TransparentUnionAttr>();
}

class Lowering {
  UnitContext &unit;
  ASTContext &ctx;
  const FunctionDecl *fd;
  fir::Function fn;
  std::unique_ptr<CFG> cfg;

  llvm::DenseMap<const VarDecl *, ExprP> vars;
  llvm::StringMap<unsigned> nameCount;
  unsigned literals = 0;
  int temps = 0;

  /// Values computed by an element: call results, x++ results, merges.
  llvm::DenseMap<const Expr *, ExprP> values;
  llvm::DenseMap<const Expr *, std::optional<int64_t>> constants;
  /// Calls emitted by the assignment or initialiser that receives them.
  llvm::DenseSet<const Stmt *> deferred;
  /// Operands the compiler inspects but never evaluates.
  llvm::DenseSet<const Stmt *> unevaluated;

  /// The block an expression finishes in.
  llvm::DenseMap<const Stmt *, const CFGBlock *> where;
  /// For a block that starts by joining ?:, && or ||: that expression.
  llvm::DenseMap<const CFGBlock *, const Expr *> joins;
  /// Value each arm contributes when its block ends: (merged expr, arm).
  llvm::DenseMap<const CFGBlock *, std::pair<const Expr *, const Expr *>> arms;

  unsigned cur = 0;
  fir::Loc here;

public:
  Lowering(UnitContext &unit, const FunctionDecl *fd) : unit(unit), ctx(unit.ctx), fd(fd) {}
  fir::Function run();

private:
  // --- declarations -------------------------------------------------------
  std::string uniqueName(StringRef base) {
    unsigned n = ++nameCount[base];
    return n == 1 ? base.str() : base.str() + "#" + std::to_string(n);
  }
  void declareVars();
  void scanCalls();

  // --- emission -----------------------------------------------------------
  fir::Block &block() { return fn.blocks[cur]; }
  fir::Stmt &assign(ExprP dst, ExprP src) {
    fir::Stmt s;
    s.loc = here;
    s.dst = std::move(dst);
    s.src = std::move(src);
    block().stmts.push_back(std::move(s));
    return block().stmts.back();
  }
  ExprP freshTemp() { return fir::mkTemp(++temps); }
  ExprP toTemp(ExprP v) {
    ExprP t = freshTemp();
    assign(t, std::move(v));
    return t;
  }
  ExprP bounded(ExprP e) { return e->depth > MaxDepth ? toTemp(e) : e; }
  /// The same for storage: its address goes to the temp, so it stays the same place.
  ExprP boundedPlace(ExprP e) {
    return e->depth > MaxDepth ? fir::mkDeref(toTemp(fir::mkAddr(e))) : e;
  }
  void opaqueStmt(std::string text) {
    fir::Stmt s;
    s.loc = here;
    s.op = fir::Stmt::Opaque;
    s.text = std::move(text);
    block().stmts.push_back(std::move(s));
  }

  // --- expressions --------------------------------------------------------
  std::optional<int64_t> constant(const Expr *e);
  ExprP value(const Expr *e);
  ExprP castValue(const CastExpr *c);
  ExprP unary(const UnaryOperator *u);
  ExprP member(const MemberExpr *m);
  ExprP condition(const Expr *e);
  ExprP truth(const Expr *e);
  ExprP mergeTemp(const Expr *e);
  ExprP convert(ExprP v, QualType from, QualType to);
  ExprP reference(const ValueDecl *d);

  // --- statements ---------------------------------------------------------
  const CallExpr *directCall(const Expr *e);
  bool isPlainCall(const CallExpr *c);
  void element(const Stmt *s);
  void call(const CallExpr *c, ExprP dst);
  void atomic(const AtomicExpr *a);
  void store(ExprP dst, const Expr *src);
  void initialise(ExprP dst, const Expr *init, std::string record = "");
  void variable(const VarDecl *vd);
  void inlineAsm(const AsmStmt *a);

  // --- control flow -------------------------------------------------------
  const Expr *lastLeaf(const Expr *e);
  void findJoins();
  void merge(const Expr *join, const Expr *arm);
  void mergeConstant(const Expr *join, bool v);
  void lowerBlock(const CFGBlock &b);
  void terminator(const CFGBlock &b, bool returned, ExprP result);
  unsigned edge(const CFGBlock &from, unsigned succ);
};

const CFGBlock *successor(const CFGBlock &b, unsigned i) {
  const CFGBlock::AdjacentBlock &a = b.succ_begin()[i];
  return a.getReachableBlock() ? a.getReachableBlock() : a.getPossiblyUnreachableBlock();
}

// ---------------------------------------------------------------------------
// Declarations

struct VarCollector : RecursiveASTVisitor<VarCollector> {
  std::vector<const VarDecl *> found;
  bool VisitVarDecl(VarDecl *d) {
    if (!isa<ParmVarDecl>(d) && d->isLocalVarDecl() && !d->hasExternalStorage()) found.push_back(d);
    return true;
  }
};

void Lowering::declareVars() {
  for (const ParmVarDecl *p : fd->parameters()) {
    std::string name = uniqueName(p->getName().empty() ? "arg" : p->getName());
    vars[p] = fir::mkVar(fir::Scope::Param, name);
    fn.params.push_back({name, unit.type(p->getType())});
  }
  VarCollector c;
  c.TraverseStmt(fd->getBody());
  for (const VarDecl *v : c.found) {
    if (vars.count(v)) continue;
    std::string name = uniqueName(v->getName());
    vars[v] = fir::mkVar(fir::Scope::Local, name);
    fn.locals.push_back({name, unit.type(v->getType()), v->isStaticLocal()});
  }
}

struct CallScanner : RecursiveASTVisitor<CallScanner> {
  std::vector<const Expr *> sources;
  std::vector<const CallExpr *> unevaluated;
  bool VisitBinaryOperator(BinaryOperator *b) {
    if (b->getOpcode() == BO_Assign) sources.push_back(b->getRHS());
    return true;
  }
  bool VisitVarDecl(VarDecl *d) {
    if (d->hasLocalStorage() && d->getInit()) sources.push_back(d->getInit());
    return true;
  }
  bool VisitCallExpr(CallExpr *c) {
    unsigned id = c->containsErrors() ? 0 : c->getBuiltinCallee();
    if (id == Builtin::BI__builtin_constant_p || id == Builtin::BI__builtin_object_size ||
        id == Builtin::BI__builtin_dynamic_object_size)
      unevaluated.push_back(c);
    return true;
  }
};

void Lowering::scanCalls() {
  CallScanner scan;
  scan.TraverseStmt(fd->getBody());
  for (const Expr *e : scan.sources)
    if (const CallExpr *c = directCall(e)) deferred.insert(c);
  std::vector<const Stmt *> work;
  for (const CallExpr *c : scan.unevaluated)
    for (const Expr *a : c->arguments()) work.push_back(a);
  while (!work.empty()) {
    const Stmt *s = work.back();
    work.pop_back();
    if (!s || !unevaluated.insert(s).second) continue;
    work.insert(work.end(), s->child_begin(), s->child_end());
  }
}

// ---------------------------------------------------------------------------
// Expressions

std::optional<int64_t> Lowering::constant(const Expr *e) {
  switch (e->getStmtClass()) {
  case Stmt::MemberExprClass:
  case Stmt::ArraySubscriptExprClass:
  case Stmt::StmtExprClass: return std::nullopt;
  default: break;
  }
  if (const auto *r = dyn_cast<DeclRefExpr>(e); r && isa<VarDecl>(r->getDecl())) return std::nullopt;
  if (e->isValueDependent() || e->containsErrors() || !e->getType()->isIntegralOrEnumerationType())
    return std::nullopt;
  auto it = constants.find(e);
  if (it != constants.end()) return it->second;
  std::optional<int64_t> out;
  if (auto v = e->getIntegerConstantExpr(ctx)) {
    // Same low 64 bits: SIZE_MAX comes out as -1.
    if (v->getBitWidth() <= 64) out = v->isSigned() ? v->getSExtValue() : (int64_t)v->getZExtValue();
  }
  constants[e] = out;
  return out;
}

ExprP Lowering::reference(const ValueDecl *d) {
  if (const auto *f = dyn_cast<FunctionDecl>(d)) return fir::mkFunc(unit.functionId(f));
  if (const auto *v = dyn_cast<VarDecl>(d)) {
    auto it = vars.find(v);
    if (it != vars.end()) return it->second;
    return fir::mkVar(fir::Scope::Global, unit.globalId(v));
  }
  if (const auto *c = dyn_cast<EnumConstantDecl>(d))
    return fir::mkInt(c->getInitVal().extOrTrunc(64).getSExtValue());
  return fir::mkOpaque(d->getNameAsString());
}

ExprP Lowering::mergeTemp(const Expr *e) {
  ExprP &t = values[e];
  if (!t) t = freshTemp();
  return t;
}

ExprP Lowering::convert(ExprP v, QualType from, QualType to) {
  if (unit.sameRepr(from, to)) return v;
  return fir::mkCast(unit.type(to), std::move(v));
}

static ExprP zeroOf(QualType t) {
  if (t->isPointerType() || t->isNullPtrType()) return fir::mkNull();
  if (t->isRealFloatingType()) return fir::mkFloat(0);
  return fir::mkInt(0);
}

ExprP Lowering::castValue(const CastExpr *c) {
  const Expr *sub = c->getSubExpr();
  switch (c->getCastKind()) {
  case CK_NullToPointer: return fir::mkNull();
  case CK_LValueToRValue: {
    ExprP v = value(sub);
    return c->getType()->isPointerType() ? bounded(v) : v;
  }
  case CK_ToVoid:
  case CK_NoOp:
  case CK_BitCast:
  case CK_ArrayToPointerDecay:
  case CK_FunctionToPointerDecay:
  case CK_BuiltinFnToFnPtr: return value(sub);
  case CK_IntegralToBoolean:
  case CK_PointerToBoolean:
  case CK_FloatingToBoolean:
    return bounded(fir::mkBin("!=", value(sub), zeroOf(sub->getType())));
  default: return bounded(convert(value(sub), sub->getType(), c->getType()));
  }
}

ExprP Lowering::unary(const UnaryOperator *u) {
  const Expr *sub = u->getSubExpr();
  switch (u->getOpcode()) {
  case UO_Deref: return fir::mkDeref(value(sub));
  case UO_AddrOf: return bounded(fir::mkAddr(value(sub)));
  case UO_Plus: return value(sub);
  case UO_Minus: return bounded(fir::mkUn("-", value(sub)));
  case UO_Not: return bounded(fir::mkUn("~", value(sub)));
  case UO_LNot: return bounded(fir::mkUn("!", condition(sub)));
  case UO_PreInc:
  case UO_PreDec: return value(sub);
  default: return fir::mkOpaque(unit.text(u));
  }
}

/// Members of anonymous structs and unions belong to the nearest named record,
/// as in the source: `s->x`, never `s-><anonymous>.x`.
ExprP Lowering::member(const MemberExpr *m) {
  const auto *field = dyn_cast<FieldDecl>(m->getMemberDecl());
  if (!field) return fir::mkOpaque(unit.text(m));
  while (const auto *outer = dyn_cast<MemberExpr>(m->getBase()->IgnoreParenImpCasts())) {
    const auto *f = dyn_cast<FieldDecl>(outer->getMemberDecl());
    if (m->isArrow() || !f || !f->isAnonymousStructOrUnion()) break;
    m = outer;
  }
  ExprP base = value(m->getBase());
  base = m->isArrow() ? fir::mkDeref(base) : boundedPlace(base);
  const RecordDecl *rd = cast<FieldDecl>(m->getMemberDecl())->getParent();
  return fir::mkField(base, unit.recordName(rd), field->getNameAsString());
}

/// The value of an expression, free of side effects.
ExprP Lowering::value(const Expr *e) {
  e = skipSyntax(e);
  if (const auto *o = dyn_cast<OpaqueValueExpr>(e); o && o->getSourceExpr())
    return value(o->getSourceExpr());
  if (e->containsErrors()) {
    auto known = values.find(e);
    return known != values.end() ? known->second : fir::mkOpaque(unit.text(e));
  }
  if (!isa<UnaryExprOrTypeTraitExpr>(e->IgnoreParenCasts()))
    if (auto v = constant(e)) return fir::mkInt(*v);
  auto known = values.find(e);
  if (known != values.end()) return known->second;

  if (const auto *c = dyn_cast<CastExpr>(e)) return castValue(c);
  if (const auto *u = dyn_cast<UnaryOperator>(e)) return unary(u);
  if (const auto *m = dyn_cast<MemberExpr>(e)) return member(m);
  if (const auto *r = dyn_cast<DeclRefExpr>(e)) return reference(r->getDecl());
  if (const auto *s = dyn_cast<ArraySubscriptExpr>(e))
    return fir::mkIndex(boundedPlace(value(s->getBase())), bounded(value(s->getIdx())));
  if (const auto *b = dyn_cast<BinaryOperator>(e)) {
    if (b->isAssignmentOp()) return value(b->getLHS());
    if (b->getOpcode() == BO_Comma) return value(b->getRHS());
    if (b->isLogicalOp()) return mergeTemp(b);
    ExprP l = value(b->getLHS());
    ExprP r = value(b->getRHS());
    return bounded(fir::mkBin(b->getOpcodeStr().str(), l, r));
  }
  if (isa<AbstractConditionalOperator>(e)) return mergeTemp(e);
  if (const auto *s = dyn_cast<StmtExpr>(e)) {
    const CompoundStmt *body = s->getSubStmt();
    const auto *last = body->body_empty() ? nullptr : dyn_cast<Expr>(body->body_back());
    return last ? value(last) : fir::mkOpaque("void");
  }
  if (const auto *t = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) {
    auto v = constant(t);
    if (!v) return fir::mkOpaque(unit.text(t));
    return t->getKind() == UETT_SizeOf ? fir::mkSizeof(*v, unit.text(t)) : fir::mkInt(*v);
  }
  if (const auto *s = dyn_cast<StringLiteral>(e))
    return fir::mkStr(s->getCharByteWidth() == 1 ? s->getBytes().str() : unit.text(s));
  if (const auto *p = dyn_cast<PredefinedExpr>(e))
    return p->getFunctionName() ? value(p->getFunctionName()) : fir::mkOpaque(unit.text(p));
  if (const auto *f = dyn_cast<FloatingLiteral>(e)) return fir::mkFloat(f->getValueAsApproximateDouble());
  if (isa<ImplicitValueInitExpr>(e)) return zeroOf(e->getType());
  if (const auto *l = dyn_cast<CompoundLiteralExpr>(e); l && isTransparentUnion(l->getType()))
    return value(l->getInitializer());
  if (const auto *i = dyn_cast<InitListExpr>(e); i && i->getNumInits() == 1) return value(i->getInit(0));
  if (const auto *c = dyn_cast<CallExpr>(e)) {
    switch (c->getBuiltinCallee()) {
    case Builtin::BI__builtin_expect:
    case Builtin::BI__builtin_expect_with_probability:
    case Builtin::BI__builtin_assume_aligned: return value(c->getArg(0));
    case Builtin::BI__builtin_constant_p: return fir::mkInt(0);
    default: break;
    }
  }
  return fir::mkOpaque(unit.text(e));
}

/// An expression used only for its truth, as written in the source.
ExprP Lowering::condition(const Expr *e) {
  for (;;) {
    e = skipSyntax(e);
    if (e->containsErrors() || constant(e)) return value(e);
    if (const auto *o = dyn_cast<OpaqueValueExpr>(e); o && o->getSourceExpr()) {
      e = o->getSourceExpr();
    } else if (const auto *c = dyn_cast<CastExpr>(e)) {
      const Expr *sub = c->getSubExpr();
      fir::TyP to = unit.type(c->getType()), from = unit.type(sub->getType());
      bool widening = c->getCastKind() == CK_IntegralCast && to->bits && from->bits &&
                      *to->bits >= *from->bits;
      if (!widening && !isBoolConversion(c)) return value(e);
      e = sub;
    } else if (const auto *call = dyn_cast<CallExpr>(e);
               call && (call->getBuiltinCallee() == Builtin::BI__builtin_expect ||
                        call->getBuiltinCallee() == Builtin::BI__builtin_expect_with_probability)) {
      e = call->getArg(0);
    } else if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot) {
      return fir::simplifyCondition(bounded(fir::mkUn("!", condition(u->getSubExpr()))));
    } else if (isLogical(e) && !where.count(e)) {
      // Its left side already branched; what is left to test is the last leaf.
      e = cast<BinaryOperator>(e)->getRHS();
    } else {
      return value(e);
    }
  }
}

/// The value of an expression as the 0 or 1 that && and || produce.
ExprP Lowering::truth(const Expr *e) {
  const Expr *s = skipSyntax(e);
  if (auto v = constant(s)) return fir::mkInt(*v != 0);
  const auto *b = dyn_cast<BinaryOperator>(s);
  const auto *u = dyn_cast<UnaryOperator>(s);
  if (s->getType()->isBooleanType() || (b && (b->isComparisonOp() || b->isLogicalOp())) ||
      (u && u->getOpcode() == UO_LNot))
    return value(s);
  return fir::mkBin("!=", value(s), zeroOf(s->IgnoreParenImpCasts()->getType()->isArrayType()
                                               ? ctx.VoidPtrTy
                                               : s->getType()));
}

// ---------------------------------------------------------------------------
// Statements

/// False for builtins that `value` sees through instead of calling.
bool Lowering::isPlainCall(const CallExpr *c) {
  switch (c->getBuiltinCallee()) {
  case Builtin::BI__builtin_expect:
  case Builtin::BI__builtin_expect_with_probability:
  case Builtin::BI__builtin_assume_aligned:
  case Builtin::BI__builtin_constant_p:
  case Builtin::BI__builtin_object_size:
  case Builtin::BI__builtin_dynamic_object_size: return false;
  default: return true;
  }
}

/// The call whose result is stored unchanged when `e` is assigned, if any.
const CallExpr *Lowering::directCall(const Expr *e) {
  if (e->containsErrors()) return nullptr;
  for (;;) {
    e = skipSyntax(e);
    const auto *c = dyn_cast<CastExpr>(e);
    if (!c) break;
    if (isBoolConversion(c) || !unit.sameRepr(c->getType(), c->getSubExpr()->getType())) return nullptr;
    e = c->getSubExpr();
  }
  const auto *c = dyn_cast<CallExpr>(e);
  if (!c || !isPlainCall(c) || c->getType()->isVoidType()) return nullptr;
  if (const FunctionDecl *f = c->getDirectCallee(); f && f->isNoReturn()) return nullptr;
  return c;
}

void Lowering::call(const CallExpr *c, ExprP dst) {
  fir::Stmt s;
  s.op = fir::Stmt::Call;
  s.loc = unit.loc(c->getBeginLoc());
  s.dst = std::move(dst);
  std::vector<unsigned> dropped;
  if (const FunctionDecl *f = c->getDirectCallee()) {
    s.func = unit.functionId(f);
    if (!unit.isEmitted(f)) libraryName(f->getNameAsString(), dropped);
  } else {
    s.callee = value(c->getCallee());
    if (s.callee->kind == fir::Expr::Deref && c->getCallee()->getType()->isFunctionType())
      s.callee = s.callee->a;
    // `(*fp)(x)` calls fp: function lvalues have no value of their own.
    const Expr *inner = c->getCallee()->IgnoreParenImpCasts();
    if (const auto *u = dyn_cast<UnaryOperator>(inner);
        u && u->getOpcode() == UO_Deref && u->getType()->isFunctionType())
      s.callee = value(u->getSubExpr());
  }
  for (unsigned i = 0; i < c->getNumArgs(); ++i)
    if (!llvm::is_contained(dropped, i)) s.args.push_back(value(c->getArg(i)));
  block().stmts.push_back(std::move(s));
}

void Lowering::atomic(const AtomicExpr *a) {
  fir::Stmt s;
  s.op = fir::Stmt::Call;
  s.loc = here;
#if LLVM_VERSION_MAJOR >= 19
  s.func = a->getOpAsString().str();
#else
  s.func = "__atomic_op";
#endif
  // Clang stores the operands as pointer, order, value, ...; restore the
  // order they are written in, leaving out the memory orders.
  const Expr *const *subs = a->getSubExprs();
  unsigned n = a->getNumSubExprs();
  bool ordered = n > 1 && a->getOp() != AtomicExpr::AO__c11_atomic_init;
  const Expr *order = ordered ? a->getOrder() : nullptr;
  const Expr *failOrder = a->isCmpXChg() ? a->getOrderFail() : nullptr;
  for (unsigned i = 0; i < n; ++i)
    if (subs[i] != order && subs[i] != failOrder) s.args.push_back(value(subs[i]));
  if (!a->getType()->isVoidType()) s.dst = values[a] = freshTemp();
  block().stmts.push_back(std::move(s));
}

/// `dst = src`, letting a call write straight to dst.
void Lowering::store(ExprP dst, const Expr *src) {
  const CallExpr *c = directCall(src);
  if (c && deferred.count(c) && where.count(c)) call(c, std::move(dst));
  else assign(std::move(dst), value(src));
}

void Lowering::initialise(ExprP dst, const Expr *init, std::string record) {
  const Expr *e = skipSyntax(init);
  if (isa<ImplicitValueInitExpr>(e) || isa<NoInitExpr>(e)) return;
  const auto *list = dyn_cast<InitListExpr>(e);
  if (!list) {
    here = unit.loc(e->getBeginLoc());
    return store(dst, init);
  }
  if (const InitListExpr *sem = list->getSemanticForm()) list = sem;
  QualType t = list->getType();
  if (t->isArrayType()) {
    if (list->isStringLiteralInit()) return initialise(dst, list->getInit(0));
    for (unsigned i = 0; i < list->getNumInits(); ++i)
      if (list->getInit(i) != list->getArrayFiller())
        initialise(fir::mkIndex(dst, fir::mkInt(i)), list->getInit(i));
    return;
  }
  const RecordDecl *rd = t->getAsRecordDecl();
  if (!rd) {
    if (list->getNumInits()) initialise(dst, list->getInit(0));
    return;
  }
  if (record.empty()) record = unit.recordName(rd);
  auto field = [&](const FieldDecl *f, const Expr *v) {
    if (f->isAnonymousStructOrUnion()) initialise(dst, v, record);
    else initialise(fir::mkField(dst, record, f->getNameAsString()), v);
  };
  if (rd->isUnion()) {
    if (list->getNumInits() && list->getInitializedFieldInUnion())
      field(list->getInitializedFieldInUnion(), list->getInit(0));
    return;
  }
  unsigned i = 0;
  for (const FieldDecl *f : rd->fields()) {
    if (isPadding(f)) continue;
    if (i >= list->getNumInits()) break;
    field(f, list->getInit(i++));
  }
}

void Lowering::variable(const VarDecl *vd) {
  auto it = vars.find(vd);
  if (it == vars.end()) return;
  const Expr *init = vd->getInit();
  if (vd->isStaticLocal()) {
    // Runs once, before the function; only a constant still holds it here.
    if (!init || !ctx.getBaseElementType(vd->getType()).isConstQualified()) return;
  } else if (!init) {
    fir::Stmt s;
    s.op = fir::Stmt::Uninit;
    s.loc = here;
    s.text = it->second->s;
    block().stmts.push_back(std::move(s));
    return;
  }
  fir::Loc declared = here;
  if (isa<InitListExpr>(skipSyntax(init))) return initialise(it->second, init);
  here = declared;
  store(it->second, init);
}

void Lowering::inlineAsm(const AsmStmt *a) {
  opaqueStmt(unit.text(a));
  for (unsigned i = 0; i < a->getNumOutputs(); ++i)
    if (const Expr *out = a->getOutputExpr(i)) assign(value(out), fir::mkOpaque("asm output"));
}

void Lowering::element(const Stmt *s) {
  if (unevaluated.count(s)) return;
  here = unit.loc(s->getBeginLoc());
  if (const auto *d = dyn_cast<DeclStmt>(s)) {
    for (const Decl *decl : d->decls())
      if (const auto *vd = dyn_cast<VarDecl>(decl)) {
        here = unit.loc(vd->getLocation());
        variable(vd);
      }
  } else if (const auto *c = dyn_cast<CallExpr>(s)) {
    if (deferred.count(c) || !isPlainCall(c)) return;
    ExprP dst = c->getType()->isVoidType() ? nullptr : freshTemp();
    call(c, dst);
    if (dst) values[c] = dst;
  } else if (const auto *a = dyn_cast<AtomicExpr>(s)) {
    atomic(a);
  } else if (const auto *c = dyn_cast<CompoundAssignOperator>(s)) {
    ExprP dst = value(c->getLHS());
    ExprP l = convert(dst, c->getLHS()->getType(), c->getComputationLHSType());
    ExprP r = value(c->getRHS());
    StringRef op = BinaryOperator::getOpcodeStr(BinaryOperator::getOpForCompoundAssignment(c->getOpcode()));
    ExprP v = fir::mkBin(op.str(), l, r);
    assign(dst, convert(v, c->getComputationResultType(), c->getLHS()->getType()));
  } else if (const auto *b = dyn_cast<BinaryOperator>(s)) {
    if (b->getOpcode() == BO_Assign) store(value(b->getLHS()), b->getRHS());
  } else if (const auto *u = dyn_cast<UnaryOperator>(s)) {
    if (!u->isIncrementDecrementOp()) return;
    ExprP dst = value(u->getSubExpr());
    if (u->isPostfix()) {
      ExprP old = freshTemp();
      assign(old, dst).droppable = true;
      values[u] = old;
    }
    ExprP one = u->getType()->isRealFloatingType() ? fir::mkFloat(1) : fir::mkInt(1);
    assign(dst, fir::mkBin(u->isIncrementOp() ? "+" : "-", dst, one));
  } else if (const auto *l = dyn_cast<CompoundLiteralExpr>(s)) {
    if (isTransparentUnion(l->getType())) return;
    std::string name = "compound#" + std::to_string(++literals);
    fn.locals.push_back({name, unit.type(l->getType())});
    ExprP var = fir::mkVar(fir::Scope::Local, name);
    initialise(var, l->getInitializer());
    values[l] = var;
  } else if (const auto *v = dyn_cast<VAArgExpr>(s)) {
    values[v] = toTemp(fir::mkOpaque(unit.text(v)));
  } else if (const auto *a = dyn_cast<AsmStmt>(s)) {
    inlineAsm(a);
  }
}

// ---------------------------------------------------------------------------
// Control flow

const Expr *Lowering::lastLeaf(const Expr *e) {
  for (;;) {
    e = e->IgnoreParens();
    if (!isLogical(e) || where.count(e)) return e;
    e = cast<BinaryOperator>(e)->getRHS();
  }
}

/// The CFG joins `?:`, `&&` and `||` in a block whose first element is that
/// expression. Work out which block each arm ends in.
void Lowering::findJoins() {
  for (const CFGBlock *b : *cfg)
    for (const CFGElement &el : *b)
      if (auto s = el.getAs<CFGStmt>()) where[s->getStmt()] = b;

  auto arm = [&](const CFGBlock *join, const Expr *merged, const Expr *value) {
    for (const Expr *e = value; e;) {
      auto it = where.find(e);
      if (it != where.end()) {
        if (it->second != join) arms[it->second] = {merged, value};
        return;
      }
      const Expr *next = skipSyntax(e->IgnoreParens());
      if (next == e) {
        const auto *c = dyn_cast<CastExpr>(e);
        next = c ? c->getSubExpr() : nullptr;
      }
      e = next;
    }
  };
  for (const CFGBlock *b : *cfg) {
    if (b->empty()) continue;
    auto first = b->front().getAs<CFGStmt>();
    const auto *e = first ? dyn_cast<Expr>(first->getStmt()) : nullptr;
    if (!e) continue;
    if (isLogical(e)) {
      joins[b] = e;
      arm(b, e, lastLeaf(cast<BinaryOperator>(e)->getRHS()));
    } else if (const auto *c = dyn_cast<AbstractConditionalOperator>(e)) {
      if (c->getType()->isVoidType()) continue;
      joins[b] = e;
      if (isa<ConditionalOperator>(c)) arm(b, e, c->getTrueExpr());
      arm(b, e, c->getFalseExpr());
    }
  }
}

void Lowering::merge(const Expr *join, const Expr *arm) {
  here = unit.loc(arm->getBeginLoc());
  ExprP src = isLogical(join) ? truth(arm) : value(arm);
  ExprP raw = condition(arm);
  fir::Stmt &s = assign(mergeTemp(join), src);
  s.raw = raw;
  s.merge = s.droppable = true;
}

void Lowering::mergeConstant(const Expr *join, bool v) {
  here = unit.loc(join->getBeginLoc());
  fir::Stmt &s = assign(mergeTemp(join), fir::mkInt(v));
  s.merge = s.droppable = true;
}

/// Target of a branch edge, through a new block if the edge itself decides the
/// value of a merge: the short-circuit exits of && and ||, and `a` in `a ?: b`.
unsigned Lowering::edge(const CFGBlock &from, unsigned succ) {
  const CFGBlock *to = successor(from, succ);
  if (!to) {
    fn.blocks.emplace_back();
    return fn.blocks.size() - 1;
  }
  auto j = joins.find(to);
  if (j == joins.end()) return to->getBlockID();
  const auto *term = dyn_cast_or_null<Expr>(from.getTerminatorStmt());
  const auto *elvis = dyn_cast_or_null<BinaryConditionalOperator>(term);
  bool shortCircuit = term && isLogical(term) && isLogical(j->second);
  if (!shortCircuit && !(elvis && elvis == j->second && succ == 0)) return to->getBlockID();

  unsigned saved = cur;
  cur = fn.blocks.size();
  fn.blocks.emplace_back();
  if (shortCircuit) mergeConstant(j->second, succ == 0);
  else merge(j->second, elvis->getCommon());
  block().term.op = fir::Term::Goto;
  block().term.to = to->getBlockID();
  block().term.loc = here;
  unsigned id = cur;
  cur = saved;
  return id;
}

void Lowering::terminator(const CFGBlock &b, bool returned, ExprP result) {
  fir::Term t;
  t.loc = here;
  if (returned) {
    t.op = fir::Term::Return;
    t.value = std::move(result);
    block().term = std::move(t);
    return;
  }
  if (b.hasNoReturnElement() || b.succ_empty()) {
    block().term = std::move(t);  // unreachable
    return;
  }

  const Stmt *s = b.getTerminatorStmt();
  const Expr *cond = nullptr;
  if (s) {
    if (const auto *x = dyn_cast<IfStmt>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<WhileStmt>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<DoStmt>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<ForStmt>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<AbstractConditionalOperator>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<ChooseExpr>(s)) cond = x->getCond();
    else if (const auto *x = dyn_cast<BinaryOperator>(s)) cond = x->getLHS();
    here = unit.loc(cond ? cond->getBeginLoc() : s->getBeginLoc());
    t.loc = here;
  }

  if (const auto *sw = dyn_cast_or_null<SwitchStmt>(s)) {
    t.op = fir::Term::Switch;
    t.value = value(sw->getCond());
    t.to = successor(b, b.succ_size() - 1) ? successor(b, b.succ_size() - 1)->getBlockID() : 0;
    for (unsigned i = 0; i + 1 < b.succ_size(); ++i) {
      const CFGBlock *to = successor(b, i);
      const auto *label = to ? dyn_cast_or_null<CaseStmt>(to->getLabel()) : nullptr;
      if (!label) continue;
      auto lo = constant(label->getLHS());
      auto hi = label->getRHS() ? constant(label->getRHS()) : lo;
      if (lo && hi) t.cases.push_back({*lo, *hi, to->getBlockID()});
    }
    // The CFG lists cases last to first.
    std::reverse(t.cases.begin(), t.cases.end());
    if (t.value->kind == fir::Expr::Int) {
      for (auto &c : t.cases)
        if (c.lo <= t.value->i && t.value->i <= c.hi) t.to = c.to;
      t.op = fir::Term::Goto;
      t.value = nullptr;
      t.cases.clear();
    }
  } else if (b.succ_size() == 2 && cond) {
    ExprP c = condition(cond);
    bool known = c->kind == fir::Expr::Int || c->kind == fir::Expr::Null || c->kind == fir::Expr::Sizeof;
    if (known) {
      t.op = fir::Term::Goto;
      t.to = edge(b, c->kind != fir::Expr::Null && c->i != 0 ? 0 : 1);
    } else {
      t.op = fir::Term::Branch;
      t.value = c;
      t.to = edge(b, 0);
      t.els = edge(b, 1);
    }
  } else if (b.succ_size() == 1 || (isa_and_nonnull<ForStmt>(s) && !cond)) {
    t.op = fir::Term::Goto;
    t.to = edge(b, 0);
  } else {
    // Computed goto and asm goto: any of the labels.
    t.op = fir::Term::Switch;
    t.value = fir::mkOpaque(s ? unit.text(s) : "indirect goto");
    std::vector<unsigned> targets;
    for (unsigned i = 0; i < b.succ_size(); ++i)
      if (const CFGBlock *to = successor(b, i)) targets.push_back(to->getBlockID());
    for (unsigned i = 0; i + 1 < targets.size(); ++i) t.cases.push_back({i, i, targets[i]});
    if (targets.empty()) t.op = fir::Term::Unreachable;
    else t.to = targets.back();
  }
  block().term = std::move(t);
}

void Lowering::lowerBlock(const CFGBlock &b) {
  cur = b.getBlockID();
  here = unit.loc(fd->getBody()->getEndLoc());
  if (&b == &cfg->getExit()) {
    block().term.op = fir::Term::Return;
    block().term.loc = here;
    return;
  }

  bool cleansUp = false;
  for (const CFGElement &el : b) cleansUp |= el.getKind() == CFGElement::CleanupFunction;

  bool returned = false;
  ExprP result;
  for (const CFGElement &el : b) {
    if (auto s = el.getAs<CFGStmt>()) {
      const auto *ret = dyn_cast<ReturnStmt>(s->getStmt());
      if (!ret) {
        element(s->getStmt());
        continue;
      }
      returned = true;
      here = unit.loc(ret->getBeginLoc());
      const Expr *v = ret->getRetValue();
      if (v && !v->getType()->isVoidType()) {
        result = value(v);
        // The value is computed before cleanup handlers run.
        if (cleansUp) result = toTemp(result);
      }
    } else if (auto c = el.getAs<CFGCleanupFunction>()) {
      fir::Loc saved = here;
      const VarDecl *vd = c->getVarDecl();
      here = unit.loc(vd->getLocation());
      fir::Stmt call;
      call.op = fir::Stmt::Call;
      call.loc = here;
      call.func = unit.functionId(c->getFunctionDecl());
      if (!c->getFunctionDecl()->getReturnType()->isVoidType()) call.dst = freshTemp();
      call.args.push_back(fir::mkAddr(reference(vd)));
      block().stmts.push_back(std::move(call));
      here = saved;
    }
  }
  auto a = arms.find(&b);
  if (a != arms.end() && !b.hasNoReturnElement()) merge(a->second.first, a->second.second);
  terminator(b, returned, result);
}

fir::Function Lowering::run() {
  fn.id = unit.functionId(fd);
  fn.name = fd->getNameAsString();
  fn.internal = !fd->isExternallyVisible();
  fn.loc = unit.loc(fd->getLocation());
  fn.endLine = unit.loc(fd->getBody()->getEndLoc()).line;
  fn.ret = unit.type(fd->getReturnType());
  fn.variadic = fd->isVariadic();
  fn.attrs = unit.attrs(fd);
  declareVars();
  scanCalls();

  CFG::BuildOptions opts;
  opts.setAllAlwaysAdd();
  opts.PruneTriviallyFalseEdges = false;
  opts.AddImplicitDtors = true;  // __attribute__((cleanup))
  cfg = CFG::buildCFG(fd, fd->getBody(), &ctx, opts);
  if (!cfg) {
    fn.blocks.resize(1);
    here = fn.loc;
    opaqueStmt("function could not be lowered");
    block().term.op = fir::Term::Return;
    block().term.loc = here;
    return std::move(fn);
  }
  fn.blocks.resize(cfg->getNumBlockIDs());
  fn.entry = cfg->getEntry().getBlockID();
  findJoins();
  // Reverse post-order: a value's block is lowered before the blocks using it.
  llvm::ReversePostOrderTraversal<const CFG *> order(cfg.get());
  for (const CFGBlock *b : order) lowerBlock(*b);
  fir::simplify(fn);
  return std::move(fn);
}

}  // namespace

fir::Function lowerFunction(UnitContext &unit, const FunctionDecl *fd) {
  return Lowering(unit, fd).run();
}

// ---------------------------------------------------------------------------

static void collect(UnitContext &unit, const Expr *e, fir::InitFunc holder,
                    std::vector<fir::InitFunc> &out) {
  if (!e) return;
  e = skipSyntax(e);
  if (const auto *c = dyn_cast<CastExpr>(e)) return collect(unit, c->getSubExpr(), holder, out);
  if (const auto *u = dyn_cast<UnaryOperator>(e)) return collect(unit, u->getSubExpr(), holder, out);
  if (const auto *l = dyn_cast<CompoundLiteralExpr>(e))
    return collect(unit, l->getInitializer(), {}, out);
  if (const auto *c = dyn_cast<ConditionalOperator>(e)) {
    collect(unit, c->getTrueExpr(), holder, out);
    return collect(unit, c->getFalseExpr(), holder, out);
  }
  if (const auto *r = dyn_cast<DeclRefExpr>(e)) {
    if (const auto *f = dyn_cast<FunctionDecl>(r->getDecl())) {
      holder.func = unit.functionId(f);
      out.push_back(holder);
    } else if (const auto *v = dyn_cast<VarDecl>(r->getDecl()); v && v->hasGlobalStorage() && !v->isLocalVarDecl()) {
      unit.globalId(v);
    }
    return;
  }
  const auto *list = dyn_cast<InitListExpr>(e);
  if (!list) return;
  if (const InitListExpr *sem = list->getSemanticForm()) list = sem;
  const RecordDecl *rd = list->getType()->getAsRecordDecl();
  if (!rd) {
    for (const Expr *i : list->inits()) collect(unit, i, holder, out);
    return;
  }
  // `holder.record` without a field marks an anonymous member of that record.
  std::string record = !holder.record.empty() && holder.field.empty() ? holder.record : unit.recordName(rd);
  auto field = [&](const FieldDecl *f, const Expr *v) {
    collect(unit, v, {record, f->isAnonymousStructOrUnion() ? "" : f->getNameAsString(), ""}, out);
  };
  if (rd->isUnion()) {
    if (list->getNumInits() && list->getInitializedFieldInUnion())
      field(list->getInitializedFieldInUnion(), list->getInit(0));
    return;
  }
  unsigned i = 0;
  for (const FieldDecl *f : rd->fields()) {
    if (isPadding(f)) continue;
    if (i >= list->getNumInits()) break;
    field(f, list->getInit(i++));
  }
}

void collectInitFuncs(UnitContext &unit, const Expr *init, std::vector<fir::InitFunc> &out) {
  collect(unit, init, {}, out);
}
