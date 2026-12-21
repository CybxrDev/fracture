//! Whether a runtime report shows what a finding claims. The rules are
//! described in `docs/verify.md`; when in doubt, the answer is no.

use super::sanitizer::{Frame, Report, Stack};
use crate::contract::*;
use crate::ir::Loc;
use crate::program::expr::short;
use crate::scan::ScanResult;
use std::path::Path;

/// `kind` of the report made by the signal handler check.
pub const SIGNAL_CALL: &str = "unsafe call in a signal handler";

/// Faults below this address come from a NULL pointer, perhaps with the
/// offset of a field.
const NULL_PAGE: u64 = 4096;

const OVERFLOWS: [&str; 9] = [
    "heap-buffer-overflow",
    "stack-buffer-overflow",
    "stack-buffer-underflow",
    "global-buffer-overflow",
    "dynamic-stack-buffer-overflow",
    "container-overflow",
    "negative-size-param",
    "allocation-size-too-big",
    "calloc-overflow",
];

/// A line of code in a function, as both a finding and a stack can name it.
#[derive(Debug, Clone, PartialEq)]
struct Point {
    func: String,
    /// Without its directory: macOS reports do not have it.
    file: String,
    line: u32,
}

/// What a report has to show for one finding.
#[derive(Debug)]
pub struct Expected<'a> {
    finding: &'a Finding,
    /// Where the assumption is relied on.
    site: Point,
    /// Every place the finding names.
    known: Vec<Point>,
    /// Functions said to break the assumption.
    providers: Vec<&'a str>,
    /// For a signal handler: its name.
    handler: Option<&'a str>,
}

impl<'a> Expected<'a> {
    /// Fails if no runtime report can show this finding.
    pub fn of(result: &'a ScanResult, finding: &'a Finding) -> Result<Expected<'a>, String> {
        if matches!(finding.family, Family::ReturnDomain | Family::ObjectState) {
            return Err(format!(
                "no sanitizer reports a {} mismatch as such, so a finding of this family \
                 cannot be verified",
                finding.family
            ));
        }
        let a = result
            .assumption(&finding.assumption)
            .ok_or("the saved scan lacks the finding's assumption; scan again")?;
        // A race can be with any of the uses that hold the lock.
        let others = match finding.family {
            Family::SharedState => &a.guarantees[..],
            _ => &[],
        };
        let guarantees = finding.guarantees.iter().chain(others);
        let guarantees = guarantees.filter_map(|g| result.guarantee(g));
        let evidence = finding.path.iter().chain(&a.evidence);
        let mut known: Vec<Point> = evidence
            .chain(guarantees.flat_map(|g| &g.evidence))
            .map(|e| Point::new(&e.func, &e.loc))
            .collect();
        let handler = match &a.subject {
            Subject::Context { func } => Some(short(func)),
            _ => None,
        };
        let site = Point::new(&a.holder, &a.loc);
        known.push(site.clone());
        let ids = finding.guarantees.iter();
        Ok(Expected {
            finding,
            site,
            known,
            providers: ids
                .filter_map(|g| result.guarantee(g))
                .map(|g| short(&g.provider))
                .collect(),
            handler,
        })
    }

    /// What in the report matches the finding, or why it does not.
    pub fn check(&self, report: &Report) -> Result<Vec<String>, String> {
        if !self.is_kind(report) {
            return Err(format!(
                "this kind of error does not show a {} mismatch{}",
                self.finding.family,
                match self.finding.cwe {
                    Some(n) => format!(" (CWE-{n})"),
                    None => String::new(),
                }
            ));
        }
        let first = report.stacks.first().ok_or("it has no stack")?;
        let mut matched = vec![format!("kind: {}", report.kind)];
        match self.finding.family {
            Family::SignalContext => matched.extend(self.in_handler(first)?),
            Family::SharedState => matched.extend(self.race(report)?),
            Family::Lifetime => {
                matched.push(self.at_site(first, true)?);
                self.violator_in(first)?;
                // Memory on the stack is not freed by a call.
                if !report.kind.starts_with("stack-") {
                    matched.push(self.freed(report)?);
                }
            }
            Family::Nullness => {
                matched.push(self.at_site(first, false)?);
                self.violator_in(first)?;
            }
            _ => matched.push(self.at_site(first, false)?),
        }
        Ok(matched)
    }

    fn is_kind(&self, r: &Report) -> bool {
        let kind = &*r.kind;
        match self.finding.family {
            Family::Nullness => {
                kind == "SEGV" && r.address.is_some_and(|a| a < NULL_PAGE)
                    || [
                        "load of null pointer",
                        "store to null pointer",
                        "member access within null pointer",
                        "null pointer passed as argument",
                    ]
                    .iter()
                    .any(|k| kind.starts_with(k))
            }
            Family::Lifetime if self.finding.cwe == Some(415) => kind == "double-free",
            Family::Lifetime => [
                "heap-use-after-free",
                "stack-use-after-return",
                "stack-use-after-scope",
            ]
            .contains(&kind),
            Family::TrustBoundary => {
                OVERFLOWS.contains(&kind)
                    || kind.starts_with("index ") && kind.contains(" out of bounds for type")
            }
            Family::SharedState => r.tool == "ThreadSanitizer" && kind == "data race",
            Family::SignalContext => kind == SIGNAL_CALL,
            Family::ReturnDomain | Family::ObjectState => false,
        }
    }

    /// The error must be at the line of the assumption. Between that line and
    /// the error there may be library code, places the finding names, and with
    /// `through_calls` any function.
    fn at_site(&self, stack: &Stack, through_calls: bool) -> Result<String, String> {
        for f in stack.frames.iter().filter(|f| !f.runtime) {
            let at = Point::of(f)?;
            if at == self.site {
                return Ok(at.to_string());
            }
            if !through_calls && !self.known.contains(&at) {
                return Err(format!("it is in {at}, the finding in {}", self.site));
            }
        }
        Err(format!("its stack does not contain {}", self.site))
    }

    /// If the finding blames a caller, the error must come through it.
    fn violator_in(&self, stack: &Stack) -> Result<(), String> {
        let violator = short(&self.finding.violator);
        if violator == self.site.func || stack.frames.iter().any(|f| f.func == violator) {
            return Ok(());
        }
        Err(format!("it did not come through `{violator}`"))
    }

    fn freed(&self, report: &Report) -> Result<String, String> {
        let stack = report
            .stacks
            .iter()
            .find(|s| s.heading.starts_with("freed by thread"))
            .ok_or("it does not say where the memory was freed")?;
        let by = self
            .providers
            .iter()
            .find(|p| stack.frames.iter().any(|f| f.func == **p));
        let names = self.providers.join("`, `");
        let by = by.ok_or(format!("the memory was not freed by `{names}`"))?;
        // Also the right place in it: a function can free several things.
        let place = self.known_place(stack)?;
        Ok(format!("freed by `{by}`, at {place}"))
    }

    fn race(&self, report: &Report) -> Result<[String; 2], String> {
        let mut sides = report
            .stacks
            .iter()
            .filter(|s| s.heading.contains(" of size "));
        let (Some(a), Some(b)) = (sides.next(), sides.next()) else {
            return Err("it does not show both accesses".into());
        };
        let one = |this, other| {
            let here = self.at_site(this, false)?;
            self.violator_in(this)?;
            Ok([here, self.known_place(other)?.to_string()])
        };
        one(a, b).or_else(|e: String| one(b, a).map_err(|_| e))
    }

    /// The innermost frame outside libraries, if the finding names its line.
    fn known_place(&self, stack: &Stack) -> Result<Point, String> {
        let frame = stack.frames.iter().find(|f| !f.runtime);
        let at = Point::of(frame.ok_or("a stack has only library code")?)?;
        if self.known.contains(&at) {
            return Ok(at);
        }
        Err(format!("the finding does not mention {at}"))
    }

    /// The stack goes from the unsafe function to the handler.
    fn in_handler(&self, stack: &Stack) -> Result<[String; 2], String> {
        let bad = short(&self.finding.violator);
        let [called, caller, ..] = &stack.frames[..] else {
            return Err("its stack is too short".into());
        };
        let outer = stack.frames.last().map(|f| &*f.func);
        let handler = self.handler.ok_or("the finding names no handler")?;
        if called.func != bad || outer != Some(handler) {
            return Err(format!("it is not about `{bad}` called in `{handler}`"));
        }
        let at = Point::of(caller)?;
        if !self.known.contains(&at) {
            return Err(format!("the finding does not mention {at}"));
        }
        Ok([
            format!("signal handler `{handler}`"),
            format!("`{bad}` called by {at}"),
        ])
    }
}

impl Point {
    fn new(func: &str, loc: &Loc) -> Point {
        Point {
            func: short(func).into(),
            file: base_name(&loc.file),
            line: loc.line,
        }
    }

    fn of(f: &Frame) -> Result<Point, String> {
        match &f.at {
            Some((file, line)) => Ok(Point {
                func: f.func.clone(),
                file: base_name(file),
                line: *line,
            }),
            None => Err(format!(
                "it gives no line for `{}`; compile with -g, and on macOS keep the .o files or .dSYM",
                f.func
            )),
        }
    }
}

impl std::fmt::Display for Point {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "`{}` at {}:{}", self.func, self.file, self.line)
    }
}

fn base_name(path: &str) -> String {
    let name = Path::new(path).file_name();
    name.map_or(path.into(), |n| n.to_string_lossy().into_owned())
}

#[cfg(test)]
mod tests {
    use super::super::sanitizer::parse;
    use super::*;
    use crate::families::Store;

    /// A finding in `use_it` at a.c:9, where `caller` is to blame and
    /// `drop_it` freed the memory at b.c:4.
    fn check(family: Family, cwe: u32, report: &str) -> Result<Vec<String>, String> {
        let loc = |file: &str, line| Loc {
            file: file.into(),
            line,
            col: 1,
            macro_name: None,
        };
        let subject = Subject::Shared { path: "x".into() };
        let mut store = Store::default();
        let a = Assumption::new(
            family,
            "a.c::use_it",
            subject.clone(),
            Predicate::Live,
            "",
            &loc("/src/a.c", 9),
        );
        let a = store.assume(a);
        let by = Predicate::Freed {
            by: "drop_it".into(),
        };
        let g = store.guarantee(Guarantee::new(family, "drop_it", subject, by, ""));
        let mut f = Finding::new(family, &a, vec![g], "caller", "", "");
        f.cwe = Some(cwe);
        f.path = vec![Evidence::new(&loc("/src/b.c", 4), "drop_it", "")];
        store.report(f);
        let (assumptions, guarantees, findings) = store.finish();
        let result = ScanResult {
            version: 1,
            root: String::new(),
            families: vec![],
            units: vec![],
            failed: vec![],
            functions: 0,
            assumptions,
            guarantees,
            findings,
        };
        let expected = Expected::of(&result, &result.findings[0]).unwrap();
        expected.check(&parse(report, 7)[0])
    }

    const USED: &str = "\
==7==ERROR: AddressSanitizer: heap-use-after-free on address 0x1 at pc 0x1
    #0 0x1 in deeper c.c:2
    #1 0x1 in use_it a.c:9
    #2 0x1 in caller a.c:20

freed by thread T0 here:
    #0 0x1 in free+0x7c (libclang_rt.asan_osx_dynamic.dylib:arm64e+0x41368)
    #1 0x1 in drop_it b.c:4
";

    #[test]
    fn a_use_after_free_needs_all_its_parts() {
        let refused = |from: &str, to: &str, why: &str| {
            assert!(USED.contains(from));
            let e = check(Family::Lifetime, 416, &USED.replace(from, to)).unwrap_err();
            assert!(e.contains(why), "{e}");
        };
        check(Family::Lifetime, 416, USED).unwrap();
        refused("a.c:9", "a.c:10", "does not contain `use_it` at a.c:9");
        refused("a.c:9", "(prog:arm64+0x1)", "no line for `use_it`");
        refused("in caller", "in stranger", "did not come through `caller`");
        refused("in drop_it", "in other", "not freed by `drop_it`");
        refused("b.c:4", "b.c:5", "does not mention `drop_it` at b.c:5");
        refused("freed by", "allocated by", "where the memory was freed");
        assert!(
            check(Family::Lifetime, 415, USED).is_err(),
            "not a double free"
        );
        assert!(check(Family::Nullness, 476, USED).is_err());
    }

    #[test]
    fn stack_memory_has_no_freeing_call() {
        for kind in ["stack-use-after-return", "stack-use-after-scope"] {
            let report = USED.replace("heap-use-after-free", kind);
            let report = report.split("\n\n").next().unwrap();
            check(Family::Lifetime, 416, report).unwrap();
        }
    }

    #[test]
    fn kinds_for_the_other_families() {
        let report = |header: &str| {
            format!("{header}\n    #0 0x1 in use_it a.c:9\n    #1 0x1 in caller a.c:20\n")
        };
        let index = report("a.c:9:3: runtime error: index 9 out of bounds for type 'int[4]'");
        check(Family::TrustBoundary, 125, &index).unwrap();
        let size = report("==7==ERROR: AddressSanitizer: negative-size-param: (size=-1)");
        check(Family::TrustBoundary, 195, &size).unwrap();
        let size = report("==7==ERROR: AddressSanitizer: requested allocation size 0xffff exceeds");
        check(Family::TrustBoundary, 789, &size).unwrap();
        let null =
            report("==7==ERROR: AddressSanitizer: SEGV on unknown address 0x000000000008 (pc");
        check(Family::Nullness, 476, &null).unwrap();
        assert!(check(Family::TrustBoundary, 125, &null).is_err());
        let wild =
            report("==7==ERROR: AddressSanitizer: SEGV on unknown address 0x000041414141 (pc");
        assert!(check(Family::Nullness, 476, &wild).is_err());
        // A caller's line does not count if the crash is in an unnamed function.
        let below = null.replacen("    #0", "    #0 0x1 in helper a.c:3\n    #1", 1);
        let e = check(Family::Nullness, 476, &below).unwrap_err();
        assert!(e.contains("it is in `helper` at a.c:3"), "{e}");
    }
}
