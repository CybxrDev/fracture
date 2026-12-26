//! Checks what the fixtures' line markers cannot: who is blamed, what the
//! evidence says, and how findings are ranked.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan_with(case: &Path, extra: &[&str]) -> ScanResult {
    // Tests run at the same time, some on the same fixture.
    let test = std::thread::current().name().unwrap().to_string();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("shared-state")
        .join(test)
        .join(format!(
            "{}{}",
            case.file_stem().unwrap().to_str().unwrap(),
            extra.len()
        ));
    std::fs::create_dir_all(&work).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "shared-state"])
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
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/shared-state");
    scan_with(&dir.join(fixture), &[])
}

fn short(id: &str) -> &str {
    id.rsplit("::").next().unwrap()
}

/// The one finding blamed on a function.
fn by<'a>(r: &'a ScanResult, violator: &str) -> &'a Finding {
    let all: Vec<_> = r
        .findings
        .iter()
        .filter(|f| short(&f.violator) == violator)
        .collect();
    match all[..] {
        [f] => f,
        _ => panic!("{} findings in {violator}", all.len()),
    }
}

fn factors(f: &Finding) -> Vec<&str> {
    f.factors.iter().map(|x| x.name.as_str()).collect()
}

#[test]
fn both_sides_and_the_counts_are_recorded() {
    let r = scan("weights.c");
    let f = by(&r, "far_away");
    assert_eq!(factors(f)[0], "7 of 11 uses of `acc.sum` hold `acc.mu`");
    let a = r.assumption(&f.assumption).unwrap();
    assert_eq!(a.status, Status::Mismatched);
    assert_eq!(
        a.subject,
        Subject::Shared {
            path: "acc.sum".into()
        }
    );
    assert_eq!(
        r.guarantee(&f.guarantees[0]).unwrap().predicate,
        Predicate::HeldLock {
            lock: "acc.mu".into()
        }
    );
    let steps: Vec<&str> = f.path.iter().map(|e| e.func.as_str()).collect();
    assert_eq!(steps, ["acc_add", "far_away"]);

    // A field nobody touches without the lock.
    let r = scan("unpublished.c");
    let open = Subject::Shared {
        path: "conn.open".into(),
    };
    let users: Vec<_> = r.assumptions.iter().filter(|a| a.subject == open).collect();
    assert_eq!(users.len(), 3);
    assert!(users.iter().all(|a| a.status == Status::Satisfied));
}

#[test]
fn the_caller_that_forgot_the_lock_is_blamed() {
    let r = scan("callers.c");
    let f = by(&r, "pool_enter_wrong");
    assert_eq!(
        r.assumption(&f.assumption).unwrap().holder,
        "callers.c::pool_note"
    );
    assert!(factors(f).contains(&"other callers hold the lock"));

    // Not every way into the function that forgot it.
    let r = scan("wrappers.c");
    assert_eq!(r.findings.len(), 1);
    by(&r, "req_start_with");

    // Through a thread started by the program, two calls away.
    let r = scan("threads.c");
    let f = by(&r, "timer");
    let steps: Vec<&str> = f.path.iter().map(|e| short(&e.func)).collect();
    assert_eq!(steps[1..], ["timer", "clear_all", "clear_sum"]);
    assert!(factors(f).contains(&"the program starts threads"));
}

#[test]
fn stronger_evidence_ranks_higher() {
    let r = scan("weights.c");
    let c = |f| by(&r, f).confidence;
    assert!(c("after_unlock") > c("far_away"));
    assert!(c("withdraw") > c("far_away"));
    assert!(c("far_away") > c("statistics"));
    assert_eq!(by(&r, "withdraw").cwe, Some(367));
    assert_eq!(by(&r, "after_unlock").cwe, Some(362));
    assert_eq!(
        by(&r, "after_unlock").classification,
        Classification::StrongCandidate
    );
    assert_eq!(
        by(&r, "statistics").classification,
        Classification::PotentialIssue
    );
}

#[test]
fn a_model_can_describe_foreign_locks() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("shared-state-model");
    std::fs::create_dir_all(&dir).unwrap();
    let source = "
        struct gate; void gate_in(struct gate *); void gate_out(struct gate *);
        struct s { struct gate *g; int n; };
        void a(struct s *s) { gate_in(s->g); s->n++; gate_out(s->g); }
        void b(struct s *s) { gate_in(s->g); s->n--; gate_out(s->g); }
        void c(struct s *s) { gate_in(s->g); s->n = 0; gate_out(s->g); }
        void d(struct s *s) { s->n = 1; }
    ";
    let model = "
        [[fn]]
        names = ['gate_in']
        locks = [{ arg = 0, op = 'acquire' }]
        [[fn]]
        names = ['gate_out']
        locks = [{ arg = 0, op = 'release' }]
    ";
    let (c, toml) = (dir.join("gate.c"), dir.join("gate.toml"));
    std::fs::write(&c, source).unwrap();
    std::fs::write(&toml, model).unwrap();
    assert!(scan_with(&c, &[]).findings.is_empty());
    let r = scan_with(&c, &["--model", toml.to_str().unwrap()]);
    assert_eq!(by(&r, "d").title, "`d` changes `s.n` without holding `s.g`");
}

#[test]
fn one_forgotten_lock_is_one_finding() {
    let r = scan("one_call.c");
    let by_log = r
        .findings
        .iter()
        .filter(|f| short(&f.violator) == "zone_log");
    assert_eq!(by_log.count(), 1);
}

#[test]
fn an_assertion_without_the_lock_counts_for_less() {
    let r = scan("assertions.c");
    let f = by(&r, "fetch_next");
    assert!(factors(f).contains(&"only read to assert something, then changed"));
    assert!(f.classification != Classification::StrongCandidate);
}

#[test]
fn a_lock_every_change_holds_is_enough() {
    let r = scan("home_made.c");
    let about = |n: &str| r.findings.iter().any(|f| short(&f.violator) == n);
    assert!(!about("zone_set_db") && !about("zone_clear_db"));
    assert!(about("zone_renumber") && about("zone_forget_db"));
}
