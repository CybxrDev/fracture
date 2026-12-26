//! Checks what the fixtures' line markers cannot: how findings are ranked.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan(fixture: &str) -> ScanResult {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let case = root.join("tests/fixtures/return-domain").join(fixture);
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("return-domain")
        .join(fixture);
    std::fs::create_dir_all(&work).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_fracture"));
    command
        .current_dir(&work)
        .args(["scan", "--json", "--family", "return-domain"]);
    let out = command.arg(case).output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn a_status_beside_a_failure_is_weaker_than_a_second_failure() {
    let r = scan("statuses.c");
    let class = |violator: &str| {
        let mut all = r.findings.iter().filter(|f| f.violator == violator);
        all.next()
            .unwrap_or_else(|| panic!("nothing about {violator}"))
            .classification
    };
    assert_eq!(class("misses_a_status"), Classification::PotentialIssue);
    assert_eq!(class("misses_a_failure"), Classification::StrongCandidate);
    assert_eq!(
        class("misses_the_only_failure"),
        Classification::StrongCandidate
    );
}

#[test]
fn an_error_taken_for_yes_is_strong_without_its_number() {
    let r = scan("verdicts.c");
    assert_eq!(r.findings.len(), 2);
    for f in &r.findings {
        let strong = f.classification == Classification::StrongCandidate;
        assert!(strong, "{} {:?}", f.title, f.factors);
    }
}

/// Per function with a finding: whether each is strong.
fn strength(r: &ScanResult) -> std::collections::BTreeMap<&str, Vec<bool>> {
    let mut out = std::collections::BTreeMap::<_, Vec<bool>>::new();
    for f in &r.findings {
        let strong = f.classification == Classification::StrongCandidate;
        assert_eq!(strong, f.confidence >= 0.7);
        out.entry(f.violator.as_str()).or_default().push(strong);
    }
    out
}

#[test]
fn rights_kept_by_mistake_are_strong() {
    let r = scan("dropped.c");
    for (function, strong) in strength(&r) {
        assert_eq!(strong, [true], "{function}");
    }
    let by = |name: &str| {
        let mut all = r.findings.iter();
        all.find(|f| f.violator.ends_with(name)).unwrap()
    };
    let f = by("runs_a_program");
    assert_eq!(f.cwe, Some(273));
    assert!(f.why.contains("run another program (`execv`)"), "{}", f.why);
    // Where the rights are used, in the caller.
    let notes: Vec<_> = by("become").path.iter().map(|e| e.func.as_str()).collect();
    assert_eq!(notes.len(), 3, "{notes:?}");
    assert!(notes[0].ends_with("become") && notes[1..].iter().all(|n| *n == "session"));
    // A refusal of the own user takes more than one of another.
    assert!(by("own_user").confidence < f.confidence);
}

#[test]
fn text_without_a_limit_is_strong_and_short_text_is_weak() {
    let r = scan("wanted.c");
    let weak = ["answers", "list", "name", "numbers"];
    for (function, strong) in strength(&r) {
        assert_eq!(strong, [!weak.contains(&function)], "{function}");
    }
    let by = |name: &str| r.findings.iter().find(|f| f.violator == name).unwrap();
    assert_eq!(by("sends_too_much").cwe, Some(125));
    assert_eq!(by("ends_the_string").cwe, Some(787));
    // Kept in a field: the path starts where the length was made.
    assert_eq!(by("deliver").path[0].func, "prepare");
}

#[test]
fn a_code_nearly_everybody_misses_is_weaker() {
    let r = scan("habits.c");
    assert_eq!(r.findings.len(), 15, "{:#?}", r.findings);
    for f in r.findings {
        let habit = f.factors.iter().any(|x| x.name.contains("do the same"));
        assert_eq!(habit, f.violator.contains("misses"), "{f:#?}");
    }
}

#[test]
fn what_needs_a_system_call_to_fail_ranks_below_what_a_peer_can_cause() {
    let r = scan("needs_failure.c");
    let by = |name: &str| r.findings.iter().find(|f| f.violator == name).unwrap();
    let (fork, recv) = (by("in_parent"), by("has_more"));
    assert!(fork.confidence < recv.confidence, "{:?}", fork.factors);
    assert_eq!(fork.classification, Classification::StrongCandidate);
}
