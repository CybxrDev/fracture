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
