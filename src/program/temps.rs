//! Temporaries in text for people. The frontend invents `%3`, so no reader
//! can know it: they see what the source has in its place.

use super::expr::{self, show};
use super::{FnIdx, Program};
use crate::ir::*;

/// Longer replacements hide more than they tell.
const LONGEST: usize = 60;
/// Temporaries inside the replacement of a temporary.
const DEEPEST: usize = 4;
const UNKNOWN: &str = "(...)";

/// Splits `text` into parts; true for the names of temporaries. Conversions
/// such as `"%5d"` in a quoted string are not names.
pub fn split(text: &str) -> Vec<(bool, &str)> {
    let bytes = text.as_bytes();
    let (mut parts, mut from, mut i) = (vec![], 0, 0);
    let (mut quoted, mut last) = (false, b' ');
    while i < bytes.len() {
        let digits = bytes[i + 1..].iter().take_while(|b| b.is_ascii_digit());
        let end = i + 1 + digits.count();
        let after = bytes.get(end).copied().unwrap_or(b' ');
        let starts = !quoted && !last.is_ascii_alphanumeric() && !b"%_)]".contains(&last);
        if bytes[i] == b'%' && end > i + 1 && starts && !after.is_ascii_alphanumeric() {
            parts.push((false, &text[from..i]));
            parts.push((true, &text[i..end]));
            (from, i, last) = (end, end, b'0');
            continue;
        }
        match bytes[i] {
            b'\\' if quoted => i += 1,
            b'"' => quoted = !quoted,
            _ => {}
        }
        last = bytes[i.min(bytes.len() - 1)];
        i += 1;
    }
    parts.push((false, &text[from.min(text.len())..]));
    parts
}

impl Program {
    /// `text`, which is about `f`, with every temporary replaced by what it
    /// holds: `*%2` becomes `*next(...)`.
    pub fn without_temps(&self, f: FnIdx, text: &str) -> String {
        self.replace_temps(f, text, DEEPEST)
    }

    /// What the source has in place of a temporary of `f`.
    pub fn temp_source(&self, f: FnIdx, name: &str) -> String {
        self.source_of(f, name, DEEPEST)
    }

    fn replace_temps(&self, f: FnIdx, text: &str, depth: usize) -> String {
        let parts = split(text).into_iter();
        let parts = parts.map(|(temp, part)| match temp {
            true => self.source_of(f, part, depth),
            false => part.into(),
        });
        parts.collect()
    }

    fn source_of(&self, f: FnIdx, name: &str, depth: usize) -> String {
        if depth == 0 {
            return UNKNOWN.into();
        }
        let shown = |e: &Expr| self.replace_temps(f, &show(e), depth - 1);
        let is_it = |e: &Expr| matches!(e, Expr::Var { scope: Scope::Temp, name: n } if n == name);
        let stmts = self.func(f).blocks.iter().flat_map(|b| &b.stmts);
        let set: Vec<String> = stmts
            .filter_map(|s| match &s.kind {
                StmtKind::Call {
                    dst: Some(dst),
                    callee,
                    args,
                } if is_it(dst) => {
                    let callee = match callee {
                        Callee::Direct { func } => expr::short(func).into(),
                        Callee::Indirect { expr } => shown(expr),
                    };
                    let args = if args.is_empty() { "()" } else { UNKNOWN };
                    Some(callee + args)
                }
                StmtKind::Assign { dst, src } if is_it(dst) => Some(match src {
                    Expr::Opaque { .. } => UNKNOWN.into(),
                    Expr::Bin { .. } | Expr::Cast { .. } => format!("({})", shown(src)),
                    _ => shown(src),
                }),
                _ => None,
            })
            .collect();
        let text = match &set[..] {
            [one] => one.clone(),
            // `?:`, `&&` and `||`: the test is somewhere before.
            [a, b] => format!("(... ? {a} : {b})"),
            _ => UNKNOWN.into(),
        };
        match text.len() > LONGEST {
            true => UNKNOWN.into(),
            false => text,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Models;
    use crate::testkit::*;

    #[test]
    fn temporaries_read_like_the_source() {
        let body = vec![
            call(Some(temp("%1")), "next", vec![local("s")]),
            set(temp("%2"), local("p")),
            if_(
                local("c"),
                vec![set(temp("%3"), int(1))],
                vec![set(temp("%3"), temp("%1"))],
            ),
            icall(Some(temp("%4")), arrow(temp("%2"), "ops", "get"), vec![]),
            set(temp("%5"), bin("+", temp("%4"), int(1))),
            set(temp("%6"), temp("%6")),
            ret_void(),
        ];
        let u = unit("/p/a.c").with(func("f", void()).body(body));
        let p = Program::new([u], Models::default());
        let f = p.find("f").unwrap();
        for (text, want) in [
            ("reads `*%2`", "reads `*p`"),
            ("`%1 + 1` bytes", "`next(...) + 1` bytes"),
            ("`a[%3]`", "`a[(... ? 1 : next(...))]`"),
            ("`%5`", "`(p->get() + 1)`"),
            ("`%6`", "`(...)`"),
            ("`%9`", "`(...)`"),
            (
                "`\"%5d \\\" %1\"`, `x%2` and 5 % 2",
                "`\"%5d \\\" %1\"`, `x%2` and 5 % 2",
            ),
            ("ends in %", "ends in %"),
            ("\"\\", "\"\\"),
        ] {
            assert_eq!(p.without_temps(f, text), want);
        }
    }
}
