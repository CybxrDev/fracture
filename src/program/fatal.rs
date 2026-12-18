//! Calls that end the process with a signal.

use super::expr::const_int;
use super::models::ContextKind;
use super::{FnRef, Point, Program, ProgramSet, Registration};
use crate::ir::Expr;
use std::collections::HashSet;

/// Signals that mark a fault and end the process unless handled, with the
/// same number on every platform: SIGILL, SIGTRAP, SIGABRT, SIGFPE, SIGKILL
/// and SIGSEGV.
const FATAL: [i64; 6] = [4, 5, 6, 8, 9, 11];

/// How many wrappers around `sigaction` are followed.
const MAX_DEPTH: u32 = 4;

/// Calls that raise a fatal signal no handler is installed for.
pub(super) fn find(p: &Program) -> HashSet<Point> {
    let mut out = HashSet::new();
    let handlers: Vec<&Registration> = p.calls().registrations(ContextKind::Signal).collect();
    for (f, _) in p.functions() {
        for site in p.calls().sites_in(f) {
            let mut raised = site.callees().filter_map(|t| p.model(&t.func)?.raises);
            let (Some(i), Some(call)) = (raised.next(), p.call(site.at)) else {
                continue;
            };
            let Some(signal) = call.args.get(i as usize).and_then(const_int) else {
                continue;
            };
            let handled = || {
                let mut handlers = handlers.iter();
                handlers.any(|r| may_handle(p, r, signal, p.programs(f)))
            };
            if FATAL.contains(&signal) && !handled() {
                out.insert(site.at);
            }
        }
    }
    out
}

fn may_handle(p: &Program, r: &Registration, signal: i64, programs: &ProgramSet) -> bool {
    let Some(call) = p.call(r.at) else {
        return true;
    };
    if !p.programs(r.at.func).meets(programs) {
        return false;
    }
    match r.signal.and_then(|i| call.args.get(i as usize)) {
        Some(e) => may_be(p, r, r.at, e, signal, programs, 0),
        None => true,
    }
}

/// Whether the handler of `r` may be installed for `signal`, given that `e`,
/// evaluated at `at`, says for which.
fn may_be(
    p: &Program,
    r: &Registration,
    at: Point,
    e: &Expr,
    signal: i64,
    programs: &ProgramSet,
    depth: u32,
) -> bool {
    if let Some(v) = const_int(e) {
        return v == signal;
    }
    let param = match super::expr::strip_casts(e) {
        Expr::Var { name, .. } => p.param_index(at.func, name),
        _ => None,
    };
    let Some(param) = param.filter(|_| depth < MAX_DEPTH) else {
        return true;
    };
    // A wrapper: its callers say which signal, and mostly which handler.
    let mentions = p.calls().mentions(&r.handler);
    let fixed = mentions.is_empty() || mentions.iter().any(|m| m.func == at.func);
    let callers = p.calls().callers(&FnRef::Def(at.func)).iter();
    callers.into_iter().any(|c| {
        let Some(call) = p.call(*c).filter(|_| p.programs(c.func).meets(programs)) else {
            return false;
        };
        let others = call.args.iter().enumerate();
        let mut others = others.filter(|(i, _)| *i != param as usize);
        // `signal(n, SIG_DFL)` and the like install nothing.
        let installs = fixed || others.any(|(_, a)| const_int(a).is_none());
        installs
            && call
                .args
                .get(param as usize)
                .is_none_or(|e| may_be(p, r, *c, e, signal, programs, depth + 1))
    })
}
