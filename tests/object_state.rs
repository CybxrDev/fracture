//! Checks what the fixtures' line markers cannot: who is blamed, what the
//! counts say, and how findings are ranked.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan_with(case: &Path, extra: &[&str]) -> ScanResult {
    // Tests run at the same time, some on the same fixture.
    let test = std::thread::current().name().unwrap().to_string();
    let name = case.file_stem().unwrap().to_str().unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("object-state")
        .join(test)
        .join(format!("{name}{}", extra.len()));
    std::fs::create_dir_all(&work).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "object-state"])
        .args(extra)
        .arg(case)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

fn scan(fixture: &str) -> ScanResult {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/object-state");
    scan_with(&dir.join(fixture), &[])
}

fn short(id: &str) -> &str {
    id.rsplit("::").next().unwrap()
}

/// The one finding blamed on a function.
fn by<'a>(r: &'a ScanResult, violator: &str) -> &'a Finding {
    let blamed = |f: &&Finding| short(&f.violator) == violator;
    let all: Vec<_> = r.findings.iter().filter(blamed).collect();
    match all[..] {
        [f] => f,
        _ => panic!("{} findings in {violator}", all.len()),
    }
}

fn counts(p: &Predicate) -> (u32, u32) {
    match p {
        Predicate::Usual {
            established, total, ..
        } => (*established, *total),
        p => panic!("no counts in {p:?}"),
    }
}

#[test]
fn the_counts_are_evidence() {
    let r = scan("fields.c");
    let f = by(&r, "n5");
    assert_eq!(
        f.factors[0].name,
        "4 of 5 functions make sure that `value.cache` is != 0"
    );
    let a = r.assumption(&f.assumption).unwrap();
    assert_eq!(counts(&a.predicate), (4, 5));
    let g = r.guarantee(&f.guarantees[0]).unwrap();
    assert_eq!(counts(&g.predicate), (4, 5));
    assert!(!g.evidence.is_empty());
    // Those who follow the rule are recorded too.
    let same = r.assumptions.iter().filter(|x| x.subject == a.subject);
    let kept = same.filter(|x| x.status == Status::Satisfied).count();
    assert_eq!(kept, 4);
}

#[test]
fn few_or_divided_callers_give_no_assumption() {
    let r = scan("few.c");
    assert!(r.assumptions.is_empty(), "{:?}", r.assumptions);
}

#[test]
fn a_rule_everybody_follows_is_satisfied() {
    let r = scan("idioms.c");
    assert!(r.findings.is_empty());
    let kept = r.assumptions.iter();
    let kept = kept.filter(|a| a.status == Status::Satisfied);
    assert!(kept.count() >= 5);
}

#[test]
fn the_path_joins_closing_and_use() {
    let r = scan("handles.c");
    let f = by(&r, "through_wrappers");
    let steps: Vec<&str> = f.path.iter().map(|e| short(&e.func)).collect();
    assert_eq!(
        steps,
        [
            "through_wrappers",
            "conn_drop",
            "through_wrappers",
            "conn_put"
        ]
    );
    assert_eq!(f.cwe, Some(910));
    assert_eq!(by(&r, "caller_closes_again").cwe, Some(1341));
    assert_eq!(by(&r, "never_compiled").cwe, Some(908));
}

#[test]
fn documented_rules_rank_above_habits() {
    let handles = scan("handles.c");
    let least = handles.findings.iter().map(|f| f.confidence);
    let least = least.fold(1.0, f64::min);
    for case in ["beliefs.c", "fields.c", "machine.c", "passed.c", "table"] {
        for f in &scan(case).findings {
            assert!(f.confidence < least, "{}", f.title);
        }
    }
}

#[test]
fn handlers_are_compared_within_their_table() {
    let r = scan("table");
    let f = by(&r, "on_jump");
    assert_eq!(f.cwe, Some(841));
    assert_eq!(
        f.factors[0].name,
        "5 of 6 handlers in `table` test `session.phase`"
    );
    let f = by(&r, "on_exec_early");
    assert!(f.factors[1].name.starts_with("2 of 3 functions"));
}

#[test]
fn callers_that_forget_the_same_thing_are_one_finding() {
    let r = scan("queries.c");
    let about = |f: &&Finding| f.path.iter().any(|e| short(&e.func) == "tail");
    let all: Vec<_> = r.findings.iter().filter(about).collect();
    assert_eq!(all.len(), 1);
    let named = |name: &str| all[0].path.iter().any(|e| short(&e.func) == name);
    assert!(named("t2") && named("t3") && !named("t1"));
}

#[test]
fn a_handler_is_blamed_if_its_dispatcher_refuses_errors_only() {
    let f = scan("passed.c");
    assert_eq!(by(&f, "on_welcome").cwe, Some(841));
    assert!(scan("filtered.c").findings.is_empty());
}

#[test]
fn a_model_can_describe_foreign_handles() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("object-state-model");
    std::fs::create_dir_all(&dir).unwrap();
    let source = "
        struct gate { int x; };
        void gate_up(struct gate *); void gate_down(struct gate *); int gate_pass(struct gate *);
        int early(void) { struct gate g; return gate_pass(&g); }
        int late(struct gate *g) { gate_down(g); return gate_pass(g); }
        int right(void) { struct gate g; gate_up(&g); int r = gate_pass(&g); gate_down(&g); return r; }
    ";
    let op = |name, op| {
        format!(
            "[[fn]]\nnames = ['{name}']\nhandles = [{{ arg = 0, kind = 'gate', op = '{op}' }}]\n"
        )
    };
    let model = op("gate_up", "open") + &op("gate_down", "close") + &op("gate_pass", "use");
    let (c, toml) = (dir.join("gate.c"), dir.join("gate.toml"));
    std::fs::write(&c, source).unwrap();
    std::fs::write(&toml, model).unwrap();
    assert!(scan_with(&c, &[]).findings.is_empty());
    let r = scan_with(&c, &["--model", toml.to_str().unwrap()]);
    assert_eq!(r.findings.len(), 2);
    assert_eq!(
        by(&r, "early").title,
        "`early` uses the gate `g` before it is set up"
    );
    assert_eq!(
        by(&r, "late").title,
        "`late` uses the gate `*g` after `gate_down` closed it"
    );
}

#[test]
fn scanning_twice_gives_the_same_result() {
    let ids = |r: ScanResult| -> Vec<String> { r.findings.into_iter().map(|f| f.id).collect() };
    for case in ["handles.c", "beliefs.c", "table"] {
        assert_eq!(ids(scan(case)), ids(scan(case)));
    }
}

#[test]
fn closing_again_after_a_failure_is_not_strong() {
    let r = scan("repeated_close.c");
    let strong = |f: &Finding| f.classification == Classification::StrongCandidate;
    assert!(!strong(by(&r, "close_stubbornly")));
    assert!(strong(by(&r, "close_twice")));
}

/// Findings about fields that the maker of an object left out, by field.
fn unset(fixture: &str) -> std::collections::BTreeMap<String, f64> {
    let r = scan(fixture);
    let field = |f: &Finding| match &r.assumption(&f.assumption).unwrap().subject {
        Subject::Shared { path } => path.clone(),
        s => panic!("not about a field: {s:?}"),
    };
    let out = r.findings.iter().map(|f| (field(f), f.confidence));
    out.collect()
}

#[test]
fn a_field_never_set_is_strong_and_shows_the_whole_way() {
    let r = scan("unset_next.c");
    let f = by(&r, "load");
    assert!(f.confidence >= 0.9, "{}", f.confidence);
    assert_eq!(f.cwe, Some(908));
    let a = r.assumption(&f.assumption).unwrap();
    assert_eq!(short(&a.holder), "find");
    // Made, given away, read.
    let lines: Vec<u32> = f.path.iter().map(|s| s.loc.line).collect();
    assert_eq!(lines, [25, 29, 42]);
    let g = r.guarantee(&f.guarantees[0]).unwrap();
    assert_eq!(short(&g.provider), "load");
}

#[test]
fn makers_that_set_the_field_are_recorded_as_keeping_the_rule() {
    let r = scan("unset_next.c");
    let subject = Subject::Shared {
        path: "good.next".into(),
    };
    let a = r.assumptions.iter().find(|a| a.subject == subject).unwrap();
    assert_eq!(a.status, Status::Satisfied);
    let g = r.guarantees.iter().find(|g| g.subject == subject).unwrap();
    assert_eq!(short(&g.provider), "gload");
}

#[test]
fn fields_left_out_on_some_paths_are_strong_without_an_excuse() {
    let found = unset("unset_branch.c");
    let fields: Vec<&str> = found.keys().map(|k| k.as_str()).collect();
    assert_eq!(fields, ["conn.timeout", "job.args", "msg.len", "rule.min"]);
    assert!(found.values().all(|c| *c >= 0.7), "{found:?}");
    // Set on the other paths: less sure than never set at all.
    assert!(found["conn.timeout"] < found["msg.len"]);
}

#[test]
fn a_setter_or_a_test_makes_an_unset_field_weak() {
    let found = unset("unset_later.c");
    let strong = found.iter().filter(|x| *x.1 >= 0.7);
    let strong: Vec<&str> = strong.map(|x| x.0.as_str()).collect();
    assert_eq!(strong, ["part.y", "plain.y"]);
    assert!(found["part.y"] < found["plain.y"]);
    for weak in [
        "entry.stamp",
        "row.owner",
        "sock.done",
        "tree.left",
        "tree.right",
    ] {
        assert!(found[weak] < 0.7, "{weak}: {}", found[weak]);
    }
}

/// Bytes read into a buffer that is used as a string, both sides named.
#[test]
fn unended_strings_name_who_fills_and_who_reads() {
    let r = scan("unended.c");
    let of = |holder: &str| {
        let named = |f: &&Finding| f.title.starts_with(&format!("`{holder}` "));
        r.findings.iter().find(named).unwrap()
    };
    let shown = of("show_entry");
    assert_eq!(short(&shown.violator), "load");
    assert_eq!(shown.cwe, Some(170));
    let steps: Vec<&str> = shown.path.iter().map(|e| short(&e.func)).collect();
    assert_eq!(steps, ["load", "next_entry", "show_entry", "show_entry"]);
    assert_eq!(shown.classification, Classification::StrongCandidate);
    // The wrapper cannot know how large the buffer is; its caller can.
    assert_eq!(short(&of("is_hello").violator), "through_calls");
    // Depends on how long the text is, or on what the sender promises.
    for weak in ["full_strncpy", "field_of_a_message"] {
        let f = of(weak);
        assert_eq!(f.classification, Classification::PotentialIssue, "{weak}");
    }
}

#[test]
fn a_field_filled_elsewhere_is_only_a_hint() {
    let r = scan("unended_field.c");
    let f = by(&r, "read_label");
    assert!(f.confidence < 0.7);
}

/// Strings that are ended are recorded with who ended them (ADR 0002).
#[test]
fn ended_strings_are_satisfied() {
    let r = scan("unended_safe.c");
    let ended = |a: &&Assumption| short(&a.holder) == "zero_at_the_length";
    let a = r.assumptions.iter().find(ended).unwrap();
    assert_eq!(a.status, Status::Satisfied);
    assert_eq!(a.guarantees.len(), 1);
}
