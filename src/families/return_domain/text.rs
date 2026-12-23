//! How long the text can get that a call formats or copies.

use super::{points, shared_name, written, Assignments};
use crate::ir::*;
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::models::Wanted;
use crate::program::{Call, FnIdx, FnRef, Place, Point, Program, Root};

/// How far variables, callers and callees are followed.
const MAX_DEPTH: u32 = 5;

/// The longest text an integer gives without a width: 64 bits in octal.
const INTEGER: u64 = 22;

/// The most characters a text can have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Longest {
    pub chars: u64,
    /// Not counting strings from constant tables, whose text is not known.
    /// Whoever wrote the program could see how long they are.
    pub constants: bool,
}

impl Longest {
    const CONSTANT: Longest = Longest {
        chars: 0,
        constants: true,
    };

    fn new(chars: u64) -> Longest {
        let constants = false;
        Longest { chars, constants }
    }

    pub fn plus(self, other: Longest) -> Longest {
        Longest {
            chars: self.chars + other.chars,
            constants: self.constants | other.constants,
        }
    }

    fn or(self, other: Longest) -> Longest {
        Longest {
            chars: self.chars.max(other.chars),
            constants: self.constants | other.constants,
        }
    }
}

pub(super) struct Texts<'a> {
    pub program: &'a Program,
    pub shared: &'a Assignments,
}

impl Texts<'_> {
    /// The longest text the call can want to write, without the final 0.
    /// `None` if there is no limit to be seen.
    pub fn wanted(&self, f: FnIdx, w: Wanted, call: &Call) -> Option<Longest> {
        let arg = |i: u32| call.args.get(i as usize);
        if let Some(text) = w.text {
            return self.longest(f, arg(text)?, 0);
        }
        let format = arg(w.format?)?;
        let values = call.args.get(w.format? as usize + 1..).unwrap_or(&[]);
        match strip_casts(format) {
            Expr::Str { v } => self.formatted(f, v, values),
            // A format only known by its length: every directive is at least
            // as long as nothing, and widths are taken to be absent.
            _ => values.iter().try_fold(self.longest(f, format, 0)?, |n, v| {
                Some(n.plus(self.value(f, v)?))
            }),
        }
    }

    fn value(&self, f: FnIdx, e: &Expr) -> Option<Longest> {
        let kind = self.program.type_of(f, e).map(|t| t.kind);
        match kind {
            Some(TyKind::Int) => Some(Longest::new(INTEGER)),
            Some(TyKind::Ptr | TyKind::Array) => self.longest(f, e, 0),
            None if matches!(e, Expr::Int { .. } | Expr::Sizeof { .. } | Expr::Bin { .. }) => {
                Some(Longest::new(INTEGER))
            }
            None if self.is_number(f, e) => Some(Longest::new(INTEGER)),
            None => self.longest(f, e, 0),
            _ => None,
        }
    }

    /// `ok ? n : 0`: merged from numbers.
    fn is_number(&self, f: FnIdx, e: &Expr) -> bool {
        let set = Place::of(e).and_then(|p| self.set_at(f, &p));
        let number = |at: &Point| match self.program.stmt(*at).map(|s| &s.kind) {
            Some(StmtKind::Assign { src, .. }) => {
                let kind = self.program.type_of(f, src).map(|t| t.kind);
                kind == Some(TyKind::Int) || matches!(src, Expr::Int { .. } | Expr::Bin { .. })
            }
            _ => false,
        };
        set.is_some_and(|all| !all.is_empty() && all.iter().all(number))
    }

    /// Follows a format. `None` for anything unusual.
    fn formatted(&self, f: FnIdx, format: &str, values: &[Expr]) -> Option<Longest> {
        let mut values = values.iter();
        let mut total = Longest::new(0);
        let mut rest = format.bytes().peekable();
        while let Some(c) = rest.next() {
            if c != b'%' {
                total.chars += 1;
                continue;
            }
            let mut prefix = 0;
            while let Some(flag) = rest.next_if(|c| b"-+ #0'".contains(c)) {
                prefix = if flag == b'#' { 2 } else { prefix };
            }
            let mut number = |rest: &mut std::iter::Peekable<std::str::Bytes>| {
                if rest.next_if_eq(&b'*').is_some() {
                    let n = values.next().and_then(const_int);
                    return n.map(|n| Some(n.unsigned_abs()));
                }
                let mut n = None;
                while let Some(d) = rest.next_if(u8::is_ascii_digit) {
                    let old: u64 = n.unwrap_or(0);
                    n = Some(old.checked_mul(10)?.checked_add(u64::from(d - b'0'))?);
                }
                Some(n)
            };
            let width = number(&mut rest)?.unwrap_or(0);
            let precision = match rest.next_if_eq(&b'.') {
                Some(_) => Some(number(&mut rest)?.unwrap_or(0)),
                None => None,
            };
            let mut long = 0;
            let mut short = 0;
            while let Some(m) = rest.next_if(|c| b"hlLjztq".contains(c)) {
                match m {
                    b'h' => short += 1,
                    _ => long += 1,
                }
            }
            let digits = |ten: u64, other: u64| if long > 0 { other } else { ten };
            let mut constants = false;
            let chars = match rest.next()? {
                b'%' => 1,
                b'c' if long == 0 => {
                    values.next();
                    1
                }
                c @ (b'd' | b'i' | b'u' | b'x' | b'X' | b'o') => {
                    let v = values.next()?;
                    let narrow = self.program.type_of(f, strip_casts(v));
                    let narrow = narrow.filter(|t| t.kind == TyKind::Int);
                    let (bits, signed) = match (short, narrow) {
                        (2.., _) => (8, c != b'x' && c != b'X'),
                        (1, _) => (16, c != b'x' && c != b'X'),
                        (_, Some(t)) => (t.bits.unwrap_or(64), t.signed != Some(false)),
                        _ => (64, true),
                    };
                    let most = match (const_int(v), c) {
                        (Some(n @ 0..), b'd' | b'i' | b'u') => n.to_string().len() as u64,
                        // A negative number is converted to a large one.
                        (_, b'x' | b'X') if bits < 32 && !signed => u64::from(bits) / 4,
                        (_, b'x' | b'X') => digits(8, 16),
                        (_, b'o') => digits(12, 23),
                        _ if bits <= 8 => 4,
                        _ if bits <= 16 => 6,
                        _ => digits(11, 20),
                    };
                    most.max(precision.unwrap_or(0) + 1) + prefix
                }
                b'p' => {
                    values.next();
                    18
                }
                b's' if long == 0 => {
                    let known = self.longest(f, values.next()?, 0);
                    match (known, precision) {
                        (Some(n), Some(p)) if !n.constants => n.chars.min(p),
                        (_, Some(p)) => p,
                        (n, None) => {
                            constants = n?.constants;
                            n?.chars
                        }
                    }
                }
                _ => return None,
            };
            let chars = chars.max(width);
            total = total.plus(Longest { chars, constants });
        }
        Some(total)
    }

    /// The longest string `e` can point to, as far as declarations tell.
    fn longest(&self, f: FnIdx, e: &Expr, depth: u32) -> Option<Longest> {
        if depth > MAX_DEPTH {
            return None;
        }
        let e = strip_casts(e);
        match e {
            Expr::Str { v } => return Some(Longest::new(v.len() as u64)),
            Expr::Null => return Some(Longest::new(6)),
            // The rest of a string is no longer than the string.
            Expr::Bin { op, l, .. } if op == "+" => return self.longest(f, l, depth),
            Expr::Addr { e } => match &**e {
                Expr::Index { base, .. } => return self.longest(f, base, depth),
                e => return self.array(f, e),
            },
            _ => {}
        }
        if let Some(n) = self.array(f, e) {
            return Some(n);
        }
        let p = Place::of(e)?;
        if let Some(name) = shared_name(&p) {
            let Some(set) = self.shared.get(&name) else {
                // Never set while the program runs: it is what it says at its
                // definition, if that is in this program.
                let Root::Global(g) = &p.root else {
                    return None;
                };
                let ours = self.program.global(g).is_some_and(|g| !g.is_extern);
                return (ours && !p.is_indirect()).then_some(Longest::CONSTANT);
            };
            return self.most(set, |at| self.stored(*at, depth));
        }
        if !p.path.is_empty() {
            return None;
        }
        match &p.root {
            Root::Param(n) => {
                let i = self.program.param_index(f, n)?;
                self.most(self.program.calls().callers(&FnRef::Def(f)), |c| {
                    let args = self.program.call(*c)?.args;
                    self.longest(c.func, args.get(i as usize)?, depth + 1)
                })
            }
            Root::Local(_) | Root::Temp(_) => {
                let set = self.set_at(f, &p)?;
                self.most(&set, |at| self.stored(*at, depth))
            }
            Root::Global(_) => None,
        }
    }

    /// The length of a string that fills an array.
    fn array(&self, f: FnIdx, e: &Expr) -> Option<Longest> {
        let ty = self.program.type_of(f, e)?;
        let chars = ty.elem.as_ref().is_some_and(|t| t.bits == Some(8));
        // A last member of length 0 or 1 may be longer than it says.
        let len = ty.len.filter(|n| *n > 1 && chars)?;
        (ty.kind == TyKind::Array).then_some(Longest::new(len - 1))
    }

    fn most<T>(&self, all: &[T], one: impl Fn(&T) -> Option<Longest>) -> Option<Longest> {
        if all.is_empty() {
            return None;
        }
        all.iter()
            .try_fold(Longest::new(0), |n, x| Some(n.or(one(x)?)))
    }

    /// What the statement at `at` stores.
    fn stored(&self, at: Point, depth: u32) -> Option<Longest> {
        match &self.program.stmt(at)?.kind {
            StmtKind::Assign { src, .. } => self.longest(at.func, src, depth + 1),
            _ => self.result(at, depth),
        }
    }

    fn result(&self, at: Point, depth: u32) -> Option<Longest> {
        let targets: Vec<_> = self.program.calls().site(at)?.callees().collect();
        self.most(&targets, |t| match &t.func {
            FnRef::Def(g) => {
                let ends = self.program.func(*g).blocks.iter();
                let ends: Vec<&Expr> = ends
                    .filter_map(|b| match &b.term.kind {
                        TermKind::Return { value } => value.as_ref(),
                        _ => None,
                    })
                    .collect();
                self.most(&ends, |e| self.longest(*g, e, depth + 1))
            }
            f => {
                let i = self.program.model(f)?.returns_arg?;
                let args = self.program.call(at)?.args;
                self.longest(at.func, args.get(i as usize)?, depth + 1)
            }
        })
    }

    /// Where a local is set; `None` if that may be elsewhere too. Moving a
    /// pointer along its string does not count.
    fn set_at(&self, f: FnIdx, p: &Place) -> Option<Vec<Point>> {
        let func = self.program.func(f);
        let terms = func.blocks.iter().filter_map(|b| term_expr(&b.term));
        let stmts = func.blocks.iter().flat_map(|b| &b.stmts);
        let mut addressed = false;
        for e in stmts.flat_map(stmt_exprs).chain(terms) {
            walk(e, &mut |e| {
                if let Expr::Addr { e } = e {
                    addressed |= Place::of(e).as_ref() == Some(p);
                }
            });
        }
        let moves = |s: &Stmt| match &s.kind {
            StmtKind::Assign { src, .. } => match strip_casts(src) {
                Expr::Bin { op, l, .. } if op == "+" => Place::of(l).as_ref() == Some(p),
                _ => false,
            },
            _ => false,
        };
        let set = points(self.program, f)
            .filter(|(_, s)| written(s).and_then(Place::of).as_ref() == Some(p))
            .filter(|(_, s)| !moves(s));
        (!addressed).then(|| set.map(|(at, _)| at).collect())
    }
}
