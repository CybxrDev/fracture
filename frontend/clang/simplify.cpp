#include "fir.h"
#include <functional>
#include <unordered_map>

namespace fir {

ExprP simplifyCondition(ExprP e) {
  auto negated = [](const ExprP &x) { return x->kind == Expr::Un && x->s == "!"; };
  while (negated(e) && negated(e->a)) e = e->a->a;
  return e;
}

namespace {

using Visit = std::function<void(ExprP &)>;

void forEachExpr(Function &fn, const Visit &reads, const Visit &writes) {
  for (auto &b : fn.blocks) {
    for (auto &s : b.stmts) {
      if (s.src) reads(s.src);
      if (s.callee) reads(s.callee);
      for (auto &a : s.args) reads(a);
      if (s.dst) (s.dst->kind == Expr::Temp ? writes : reads)(s.dst);
    }
    if (b.term.value) reads(b.term.value);
  }
}

void countTemps(const Expr &e, std::unordered_map<int64_t, unsigned> &uses) {
  if (e.kind == Expr::Temp) ++uses[e.i];
  if (e.a) countTemps(*e.a, uses);
  if (e.b) countTemps(*e.b, uses);
}

template <class F> void forEachTarget(Term &t, F f) {
  switch (t.op) {
  case Term::Goto: f(t.to); break;
  case Term::Branch: f(t.to); f(t.els); break;
  case Term::Switch:
    for (auto &c : t.cases) f(c.to);
    f(t.to);
    break;
  default: break;
  }
}

std::unordered_map<int64_t, unsigned> tempUses(Function &fn) {
  std::unordered_map<int64_t, unsigned> uses;
  forEachExpr(fn, [&](ExprP &e) { countTemps(*e, uses); }, [](ExprP &) {});
  return uses;
}

/// `t = v; goto J` where J only branches on t becomes a branch on v.
bool threadMerges(Function &fn) {
  auto uses = tempUses(fn);
  bool changed = false;
  for (auto &b : fn.blocks) {
    if (b.term.op != Term::Goto || b.stmts.empty() || !b.stmts.back().merge) continue;
    const Block &join = fn.blocks[b.term.to];
    if (&join == &b || !join.stmts.empty() || join.term.op != Term::Branch) continue;
    const Stmt &m = b.stmts.back();
    const Expr *c = join.term.value.get();
    bool negated = c->kind == Expr::Un && c->s == "!";
    if (negated) c = c->a.get();
    if (c->kind != Expr::Temp || c->i != m.dst->i || uses[c->i] != 1) continue;

    ExprP v = simplifyCondition(m.raw ? m.raw : m.src);
    Term t;
    if (v->kind == Expr::Int || v->kind == Expr::Null) {
      bool truth = v->kind == Expr::Int && v->i != 0;
      t.op = Term::Goto;
      t.to = truth != negated ? join.term.to : join.term.els;
      t.loc = join.term.loc;
    } else {
      t.op = Term::Branch;
      t.value = negated ? simplifyCondition(mkUn("!", v)) : v;
      t.to = join.term.to;
      t.els = join.term.els;
      t.loc = m.loc;
    }
    b.stmts.pop_back();
    b.term = std::move(t);
    changed = true;
  }
  return changed;
}

bool dropUnused(Function &fn) {
  auto uses = tempUses(fn);
  bool changed = false;
  for (auto &b : fn.blocks) {
    size_t n = 0;
    for (size_t i = 0; i < b.stmts.size(); ++i) {
      Stmt &s = b.stmts[i];
      if (s.droppable && uses[s.dst->i] == 0) continue;
      if (n != i) b.stmts[n] = std::move(s);
      ++n;
    }
    changed |= n != b.stmts.size();
    b.stmts.resize(n);
  }
  return changed;
}

/// Follows empty blocks that only jump elsewhere.
unsigned resolve(const Function &fn, unsigned id) {
  for (size_t steps = 0; steps < fn.blocks.size(); ++steps) {
    const Block &b = fn.blocks[id];
    if (!b.stmts.empty() || b.term.op != Term::Goto) break;
    id = b.term.to;
  }
  return id;
}

std::vector<unsigned> reversePostOrder(Function &fn) {
  std::vector<unsigned> order;
  std::vector<bool> seen(fn.blocks.size());
  std::vector<std::pair<unsigned, std::vector<unsigned>>> stack;
  auto push = [&](unsigned id) {
    seen[id] = true;
    std::vector<unsigned> succs;
    forEachTarget(fn.blocks[id].term, [&](unsigned &t) { succs.push_back(t); });
    stack.push_back({id, std::move(succs)});  // popped from the back: last visited first
  };
  push(fn.entry);
  while (!stack.empty()) {
    auto &top = stack.back();
    if (top.second.empty()) {
      order.push_back(top.first);
      stack.pop_back();
      continue;
    }
    unsigned next = top.second.back();
    top.second.pop_back();
    if (!seen[next]) push(next);
  }
  return {order.rbegin(), order.rend()};
}

void joinChains(Function &fn) {
  std::vector<unsigned> preds(fn.blocks.size());
  auto order = reversePostOrder(fn);
  ++preds[fn.entry];
  for (unsigned id : order) forEachTarget(fn.blocks[id].term, [&](unsigned &t) { ++preds[t]; });
  std::vector<bool> gone(fn.blocks.size());
  for (unsigned id : order) {
    if (gone[id]) continue;
    Block &b = fn.blocks[id];
    while (b.term.op == Term::Goto && b.term.to != id && preds[b.term.to] == 1) {
      unsigned next = b.term.to;
      Block &n = fn.blocks[next];
      for (auto &s : n.stmts) b.stmts.push_back(std::move(s));
      b.term = std::move(n.term);
      n.stmts.clear();
      n.term = Term();
      gone[next] = true;
    }
  }
}

void renumber(Function &fn) {
  auto order = reversePostOrder(fn);
  std::vector<unsigned> newId(fn.blocks.size());
  std::vector<Block> blocks;
  for (unsigned id : order) {
    newId[id] = blocks.size();
    blocks.push_back(std::move(fn.blocks[id]));
  }
  for (auto &b : blocks) forEachTarget(b.term, [&](unsigned &t) { t = newId[t]; });
  fn.blocks = std::move(blocks);
  fn.entry = 0;

  std::unordered_map<int64_t, int> temps;
  std::function<ExprP(const ExprP &)> rename = [&](const ExprP &e) -> ExprP {
    if (e->kind == Expr::Temp) {
      int id = temps.emplace(e->i, (int)temps.size() + 1).first->second;
      return id == e->i ? e : mkTemp(id);
    }
    ExprP a = e->a ? rename(e->a) : nullptr, b = e->b ? rename(e->b) : nullptr;
    if (a == e->a && b == e->b) return e;
    auto copy = std::make_shared<Expr>(*e);
    copy->a = std::move(a);
    copy->b = std::move(b);
    return copy;
  };
  Visit visit = [&](ExprP &e) { e = rename(e); };
  forEachExpr(fn, visit, visit);
  for (auto &b : fn.blocks)
    for (auto &s : b.stmts)
      if (s.raw) visit(s.raw);  // mentions only temps that src does
}

}  // namespace

void simplify(Function &fn) {
  bool changed = true;
  while (changed) {
    fn.entry = resolve(fn, fn.entry);
    for (auto &b : fn.blocks) forEachTarget(b.term, [&](unsigned &t) { t = resolve(fn, t); });
    // Unreachable blocks must not keep temps alive.
    renumber(fn);
    changed = threadMerges(fn);
    changed |= dropUnused(fn);
  }
  joinChains(fn);
  renumber(fn);
}

}  // namespace fir
