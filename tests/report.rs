//! `fracture report` on hand-made scan results.

use fracture::contract::*;
use fracture::families::Store;
use fracture::ir::Loc;
use fracture::scan::ScanResult;
use serde_json::Value;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Project {
    dir: PathBuf,
    store: Store,
}

impl Project {
    /// A fresh directory with a source file `src/a.c` of 60 numbered lines.
    fn new(name: &str) -> Project {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("report")
            .join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let dir = dir.canonicalize().unwrap();
        let text: String = (1..=60).map(|n| format!("\tcode_{n}();\n")).collect();
        std::fs::write(dir.join("src/a.c"), text).unwrap();
        Project {
            dir,
            store: Store::default(),
        }
    }

    fn loc(&self, line: u32) -> Loc {
        Loc {
            file: self.dir.join("src/a.c").to_str().unwrap().into(),
            line,
            col: 1,
            macro_name: None,
        }
    }

    /// A finding in `holder` at `line`, let down by `provider`.
    fn add(
        &mut self,
        (family, subject, predicate): (Family, Subject, Predicate),
        holder: &str,
        line: u32,
        provider: &str,
        confidence: f64,
    ) -> String {
        let loc = self.loc(line);
        let given = match &predicate {
            Predicate::HeldLock { .. } => predicate.clone(),
            _ => Predicate::MayBeNull,
        };
        let g = Guarantee::new(
            family,
            provider,
            subject.clone(),
            given,
            format!("`{provider}` promises little"),
        );
        let g = self.store.guarantee(g);
        let statement = format!("`{holder}` relies on it");
        let a = Assumption::new(family, holder, subject, predicate, statement, &loc);
        let a = self.store.assume(a);
        let title = format!("`{holder}` is let down");
        let mut f = Finding::new(family, &a, vec![g], holder, title, "It breaks.");
        f.cwe = Some(476);
        f.path = vec![
            Evidence::new(&self.loc(50), provider, "gives nothing"),
            Evidence::new(&loc, holder, "uses it"),
        ];
        f.factor("test reason", confidence);
        self.store.report(f)
    }

    fn save(&mut self) -> ScanResult {
        self.save_with(|_| ())
    }

    fn save_with(&mut self, change: impl FnOnce(&mut Vec<Finding>)) -> ScanResult {
        let (assumptions, guarantees, mut findings) = std::mem::take(&mut self.store).finish();
        change(&mut findings);
        let result = ScanResult {
            version: 1,
            root: format!("{}/", self.dir.display()),
            families: Family::ALL.to_vec(),
            units: vec![],
            failed: vec![],
            functions: 0,
            assumptions,
            guarantees,
            findings,
        };
        result.save(&self.dir).unwrap();
        result
    }

    fn report(&self, args: &[&str]) -> (String, i32) {
        let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
            .current_dir(&self.dir)
            .arg("report")
            .args(args)
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        (text, out.status.code().unwrap())
    }

    fn json(&self, args: &[&str]) -> Value {
        serde_json::from_str(&self.report(&[args, &["--json"]].concat()).0).unwrap()
    }

    /// The members of each group.
    fn groups(&self, args: &[&str]) -> Vec<Vec<String>> {
        let json = self.json(args);
        let ids = |g: &Value| serde_json::from_value(g["members"].clone()).unwrap();
        json["groups"].as_array().unwrap().iter().map(ids).collect()
    }
}

type Kind = (Family, Subject, Predicate);

fn result_of(func: &str) -> Kind {
    let subject = Subject::Return { func: func.into() };
    (Family::Nullness, subject, Predicate::NonNull)
}

fn object(func: &str, path: &str) -> Kind {
    let (func, path) = (func.into(), path.into());
    (
        Family::Lifetime,
        Subject::Object { func, path },
        Predicate::Live,
    )
}

fn field(path: &str, lock: &str) -> Kind {
    let predicate = Predicate::HeldLock { lock: lock.into() };
    let subject = Subject::Shared { path: path.into() };
    (Family::SharedState, subject, predicate)
}

#[test]
fn every_question_is_answered_in_text_and_markdown() {
    let mut p = Project::new("answers");
    let id = p.add(result_of("get"), "user", 10, "get", 0.8);
    p.save();
    let answers = [
        "`user` relies on it",
        "`user` at src/a.c:10",
        "`get` promises little",
        "It breaks. (CWE-476)",
        "1. src/a.c:50 in get: gives nothing",
        "0.80 = 0.80 test reason",
        "none, found by static analysis only",
        "strong candidate",
        &id,
    ];
    for format in ["text", "markdown"] {
        let (text, code) = p.report(&["--format", format]);
        assert_eq!(code, 0);
        for a in answers {
            assert!(text.contains(a), "{format} lacks {a}:\n{text}");
        }
        for label in [
            "Assumption",
            "Relied on by",
            "Not guaranteed by",
            "Why it matters",
            "Path",
            "Confidence",
            "Verification",
        ] {
            assert!(text.contains(label), "{format} lacks {label}:\n{text}");
        }
    }
}

#[test]
fn who_does_not_guarantee_it_is_not_who_relies_on_it() {
    let mut p = Project::new("blame");
    let provided = p.add(result_of("get"), "user", 10, "get", 0.8);
    let own = p.add(object("own", "p"), "own", 20, "own", 0.8);
    let caller = p.add(object("callee", "q"), "callee", 30, "drop", 0.8);
    let locked = p.add(field("s.n", "s.lock"), "racer", 40, "reader", 0.8);
    p.save_with(|findings| {
        let f = findings.iter_mut().find(|f| f.id == caller).unwrap();
        f.violator = "caller".into();
    });
    for (id, want) in [
        (provided, "`get`"),
        (own, "`own` itself"),
        (caller, "`caller`"),
        // The one named keeps the rule.
        (locked, "`racer` itself"),
    ] {
        let (text, _) = p.report(&["--finding", &id]);
        let line = text.lines().find(|l| l.contains("Not guaranteed by"));
        let line = line.unwrap().split_once(':').unwrap().1.trim();
        assert_eq!(line, want, "{text}");
    }
}

#[test]
fn excerpts_come_from_the_files_on_disk() {
    let mut p = Project::new("excerpts");
    p.add(result_of("get"), "user", 10, "get", 0.8);
    p.save();
    let (text, _) = p.report(&[]);
    assert!(text.contains(">    10 |     code_10();"), "{text}");
    assert!(text.contains("     12 |     code_12();"), "{text}");
    assert!(!text.contains("code_13"), "{text}");
    assert!(text.contains(">    50 |     code_50();"), "{text}");

    // Control characters of the analysed code stay out of the terminal.
    let file = p.dir.join("src/a.c");
    std::fs::write(&file, "x = \"\u{1b}[2J\";\n".repeat(60)).unwrap();
    p.add(result_of("get"), "user", 10, "get", 0.8);
    p.save();
    let (text, _) = p.report(&[]);
    assert!(text.contains("x = \"?[2J\";"), "{text}");

    let later = std::time::SystemTime::now() + std::time::Duration::from_secs(60);
    let open = std::fs::File::options().write(true).open(&file).unwrap();
    open.set_modified(later).unwrap();
    let (text, _) = p.report(&[]);
    assert!(text.contains("changed after the scan"), "{text}");
    assert!(!text.contains("[2J"), "{text}");

    std::fs::remove_file(&file).unwrap();
    let (text, code) = p.report(&[]);
    assert!(text.contains("cannot be read"), "{text}");
    assert_eq!(code, 0);
}

#[test]
fn findings_with_one_cause_are_one_entry() {
    let mut p = Project::new("grouping");
    // One field that several functions use without its lock.
    let a1 = p.add(field("s.n", "s.lock"), "f1", 1, "f0", 0.5);
    let a2 = p.add(field("s.n", "s.lock"), "f2", 20, "f0", 0.9);
    let a3 = p.add(field("s.n", "s.lock"), "f3", 40, "f9", 0.4);
    // Another lock, and another field next to the first use.
    let b = p.add(field("s.n", "t.lock"), "f1", 1, "f0", 0.8);
    let c = p.add(field("s.m", "s.lock"), "f1", 2, "f0", 0.7);
    // Callers of one helper.
    let d1 = p.add(result_of("get"), "f1", 3, "get", 0.65);
    let d2 = p.add(result_of("get"), "f2", 23, "get", 0.64);
    p.save();
    let want = vec![vec![a2, a1, a3], vec![b], vec![c], vec![d1, d2]];
    assert_eq!(p.groups(&[]), want);
}

#[test]
fn neighbouring_lines_need_the_same_function_and_provider() {
    let mut p = Project::new("neighbours");
    let a1 = p.add(object("f", "x"), "f", 10, "release", 0.9);
    let a2 = p.add(object("f", "y"), "f", 15, "release", 0.8);
    let far = p.add(object("f", "z"), "f", 21, "release", 0.7);
    let other_provider = p.add(object("f", "v"), "f", 11, "drop", 0.6);
    let other_function = p.add(object("g", "x"), "g", 12, "release", 0.5);
    p.save();
    let alone = [far, other_provider, other_function].map(|id| vec![id]);
    let want: Vec<_> = [vec![a1, a2]].into_iter().chain(alone).collect();
    assert_eq!(p.groups(&[]), want);
}

#[test]
fn a_group_shows_its_best_and_can_list_the_rest() {
    let mut p = Project::new("members");
    let ids: Vec<_> = (1..=6)
        .map(|n| {
            let confidence = 0.9 - f64::from(n) / 100.0;
            p.add(result_of("get"), &format!("f{n}"), n, "get", confidence)
        })
        .collect();
    let other = p.add(result_of("make"), "f1", 1, "make", 0.3);
    p.save();
    let (text, _) = p.report(&[]);
    assert!(text.contains("5 more about what `get` returns"), "{text}");
    let hint = format!("and 2 more: fracture report --finding {}", ids[0]);
    assert!(text.contains(&hint), "{text}");
    assert!(text.contains("7 findings in 2 groups"), "{text}");
    assert!(!text.contains(&ids[5]), "{text}");

    // Any member finds the group, and is then the one shown in full.
    let (text, _) = p.report(&["--finding", &ids[5]]);
    assert!(text.starts_with("1. `f6` is let down"), "{text}");
    assert!(ids.iter().all(|id| text.contains(id)), "{text}");
    assert!(!text.contains(&other), "{text}");
    assert_eq!(p.report(&["--finding", "F0"]).1, 2);
}

#[test]
fn filters_never_change_conclusions() {
    let mut p = Project::new("filters");
    let a = p.add(result_of("get"), "f1", 3, "get", 0.9);
    let b = p.add(field("s.n", "s.lock"), "b.c::f2", 20, "f0", 0.6);
    let c = p.add(object("f3", "x"), "f3", 30, "release", 0.4);
    p.save();
    let all = p.json(&[]);
    let cases: [(&[&str], &[&String]); 12] = [
        (&[], &[&a, &b, &c]),
        (&["--focus", "f1"], &[&a]),
        (&["--focus", "f2"], &[&b]),
        (&["--focus", "release", "--focus", "get"], &[&a, &c]),
        (&["--focus", "a.c"], &[&a, &b, &c]),
        (&["--focus", "src/"], &[&a, &b, &c]),
        (&["--focus", "./src/a.c"], &[&a, &b, &c]),
        (&["--family", "nullness", "--family", "lifetime"], &[&a, &c]),
        (&["--min-confidence", "0.6"], &[&a, &b]),
        (&["--limit", "2"], &[&a, &b]),
        (&["--limit", "0"], &[&a, &b, &c]),
        (&["--min-confidence", "0.5", "--limit", "1"], &[&a]),
    ];
    for (args, want) in cases {
        let json = p.json(args);
        let findings = json["findings"].as_array().unwrap();
        let ids: Vec<_> = findings.iter().map(|f| f["id"].as_str().unwrap()).collect();
        assert_eq!(ids, want.to_vec(), "{args:?}");
        for f in findings {
            assert!(all["findings"].as_array().unwrap().contains(f), "{args:?}");
        }
        assert_eq!(json["assumptions"], all["assumptions"], "{args:?}");
        let hidden = &json["hidden"];
        let hidden = hidden["by_filter"].as_u64().unwrap() + hidden["by_limit"].as_u64().unwrap();
        assert_eq!(ids.len() as u64 + hidden, 3, "{args:?}");
    }
    // The first is above the project: it says nothing about a component.
    for name in ["report", ".c", "f"] {
        assert_eq!(p.report(&["--focus", name]).1, 2, "{name}");
    }
}

#[test]
fn text_shows_twenty_groups_unless_told_otherwise() {
    let mut p = Project::new("limit");
    for n in 1..=22 {
        p.add(result_of(&format!("get{n}")), "f", n, "get", 0.5);
    }
    p.save();
    let (text, _) = p.report(&[]);
    assert!(text.contains("20 findings in 20 groups"), "{text}");
    assert!(
        text.contains("2 findings in 2 lower ranked groups"),
        "{text}"
    );
    let (text, _) = p.report(&["--limit", "0"]);
    assert!(text.contains("22 findings in 22 groups"), "{text}");
    assert_eq!(p.groups(&[]).len(), 22);
}

#[test]
fn verified_findings_come_first() {
    let mut p = Project::new("verified");
    p.add(result_of("get"), "f1", 3, "get", 0.9);
    let id = p.add(result_of("make"), "f2", 20, "make", 0.4);
    p.save_with(|findings| {
        let f = findings.iter_mut().find(|f| f.id == id).unwrap();
        f.classification = Classification::VerifiedVulnerability;
        f.verification = Some(Verification {
            tool: "a sanitizer".into(),
            command: vec![],
            report: "crashed in f2".into(),
            matched: vec![],
        });
    });
    let (text, code) = p.report(&["--limit", "1", "--fail-on", "verified"]);
    assert!(text.contains("verified vulnerability"), "{text}");
    assert!(
        text.contains("confirmed by a sanitizer: crashed in f2"),
        "{text}"
    );
    assert_eq!(code, 1);
}

#[test]
fn the_exit_code_follows_the_selected_findings() {
    let mut p = Project::new("exit");
    p.add(result_of("get"), "f1", 3, "get", 0.9);
    p.add(field("s.n", "s.lock"), "f2", 20, "f0", 0.4);
    p.save();
    let code = |args: &[&str]| p.report(args).1;
    assert_eq!(code(&[]), 0);
    assert_eq!(code(&["--fail-on", "strong"]), 1);
    assert_eq!(code(&["--fail-on", "verified"]), 0);
    assert_eq!(code(&["--fail-on", "strong", "--focus", "f2"]), 0);
    assert_eq!(code(&["--fail-on", "potential", "--focus", "f2"]), 1);
    assert_eq!(code(&["--fail-on", "strong", "--limit", "1", "--json"]), 1);
}

/// Every key and every tag value in the output is explained in the document.
#[test]
fn the_json_document_names_every_field() {
    let mut p = Project::new("schema");
    let kinds = [
        result_of("get"),
        object("f", "x"),
        field("s.n", "s.lock"),
        (
            Family::ReturnDomain,
            Subject::Param {
                func: "f".into(),
                index: 0,
                name: "p".into(),
            },
            Predicate::Values {
                ranges: vec![(0, 1)],
            },
        ),
        (
            Family::SignalContext,
            Subject::Context { func: "f".into() },
            Predicate::NotAsyncSignalSafe { calls: vec![] },
        ),
        (
            Family::ObjectState,
            Subject::Return { func: "f".into() },
            Predicate::Usual {
                what: "tests it".into(),
                established: 2,
                total: 3,
            },
        ),
    ];
    let others = [
        Predicate::MayBeNull,
        Predicate::AsyncSignalSafe,
        Predicate::Freed { by: "f".into() },
        Predicate::Bounded { by: None },
        Predicate::Untrusted {
            source: "file".into(),
        },
        Predicate::NoLock,
        Predicate::InState {
            state: "open".into(),
        },
    ];
    let subject = || Subject::Return { func: "g".into() };
    let others = others.map(|predicate| (Family::TrustBoundary, subject(), predicate));
    for (kind, n) in kinds.into_iter().chain(others).zip(1..) {
        p.add(kind, "f", n, "get", 0.5);
    }
    p.save_with(|findings| {
        findings[0].verification = Some(Verification {
            tool: "t".into(),
            command: vec![],
            report: "r".into(),
            matched: vec![],
        });
    });
    let mut json = p.json(&[]);
    json["units"] = serde_json::json!([{ "file": "", "functions": [], "diagnostics": [] }]);
    json["failed"] = serde_json::json!([{ "file": "", "reason": "" }]);
    let mut names = BTreeSet::from(["macro".to_string()]);
    collect(&json, &mut names);
    let doc = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/json.md");
    let doc = std::fs::read_to_string(doc).unwrap();
    let missing: Vec<_> = names
        .iter()
        .filter(|n| !doc.contains(&format!("`{n}`")))
        .collect();
    assert!(missing.is_empty(), "docs/json.md lacks {missing:?}");
}

fn collect(v: &Value, names: &mut BTreeSet<String>) {
    match v {
        Value::Array(items) => items.iter().for_each(|v| collect(v, names)),
        Value::Object(fields) => {
            for (k, v) in fields {
                names.insert(k.clone());
                if ["is", "kind", "status", "classification", "family"].contains(&k.as_str()) {
                    names.extend(v.as_str().map(String::from));
                }
                collect(v, names);
            }
        }
        _ => {}
    }
}
