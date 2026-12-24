//! Checks what the fixtures' line markers cannot: what is learnt about each
//! function, and how findings are ranked and explained.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan(fixture: &str) -> ScanResult {
    let case = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/lifetime")
        .join(fixture);
    // Tests run at the same time, some on the same fixture.
    let test = std::thread::current().name().unwrap().to_string();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("lifetime")
        .join(test)
        .join(fixture);
    std::fs::create_dir_all(&work).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "lifetime"])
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

/// What is said about the memory a function frees.
fn guarantees<'a>(r: &'a ScanResult, provider: &str) -> Vec<&'a str> {
    let theirs = r
        .guarantees
        .iter()
        .filter(|g| short(&g.provider) == provider);
    theirs.map(|g| g.statement.as_str()).collect()
}

#[test]
fn guarantees_say_what_is_freed_and_when() {
    let r = scan("error_paths.c");
    let of = |f| guarantees(&r, f);
    assert_eq!(
        of("parse"),
        [
            "`parse` frees `m->buf` when it returns -1",
            "`parse` leaves `m->buf` alive when it returns 0",
        ]
    );
    assert_eq!(
        of("trim"),
        ["`trim` frees `s` on some paths, and its result does not tell"]
    );
    assert_eq!(of("add"), ["`add` frees `s` when it returns 0"]);
    let r = scan("wrappers.c");
    for f in ["release", "release_twice_removed"] {
        let [g] = guarantees(&r, f)[..] else {
            panic!("{f}")
        };
        assert!(g.ends_with("always"), "{g}");
    }
}

#[test]
fn reference_counting_is_not_freeing() {
    let r = scan("safe.c");
    for f in ["node_unref", "node_put", "table_release"] {
        assert!(guarantees(&r, f).is_empty(), "{f}");
    }
    let both = [
        "`node_free` frees `n` always",
        "`node_free` frees `n->key` always",
    ];
    assert_eq!(guarantees(&r, "node_free"), both);
}

#[test]
fn checking_the_result_satisfies_the_assumption() {
    let r = scan("error_paths.c");
    let holds = |a: &&Assumption| short(&a.holder) == "uses_only_on_success";
    let a = r.assumptions.iter().find(holds).unwrap();
    assert_eq!(a.status, Status::Satisfied);
    let g = r.guarantees.iter().find(|g| g.id == a.guarantees[0]);
    assert_eq!(g.unwrap().predicate, Predicate::Live);
}

#[test]
fn certain_uses_rank_above_possible_ones_and_those_above_leftovers() {
    let r = scan("error_paths.c");
    let certain = by(&r, "caller_cleans_up_too");
    let possible = by(&r, "ignores_the_result");
    assert!(certain.confidence > possible.confidence);
    assert_eq!(certain.classification, Classification::StrongCandidate);
    assert_eq!(possible.classification, Classification::StrongCandidate);
    assert_eq!((certain.cwe, possible.cwe), (Some(415), Some(416)));

    let r = scan("fields.c");
    for f in ["drop_banner", "refill"] {
        let f = by(&r, f);
        assert_eq!(f.classification, Classification::PotentialIssue);
        assert_eq!(f.cwe, Some(825));
    }
    assert!(by(&r, "drop_banner").confidence > by(&r, "refill").confidence);
}

#[test]
fn a_pointer_to_another_object_is_not_the_freed_one() {
    let r = scan("queue_tail.c");
    for f in ["collect", "offer"] {
        assert_eq!(by(&r, f).classification, Classification::PotentialIssue);
    }
    let real = by(&r, "offer_next");
    assert_eq!(real.classification, Classification::StrongCandidate);
}

#[test]
fn the_path_joins_the_free_and_the_use_across_files() {
    let r = scan("across_files");
    let f = by(&r, "main");
    let steps: Vec<_> = f.path.iter().map(|e| short(&e.func)).collect();
    assert_eq!(
        steps,
        [
            "key_free",
            "key_import",
            "main",
            "main",
            "session_destroy",
            "key_free"
        ]
    );
    assert_eq!(
        f.title,
        "`main` calls `key_free`, which uses `k` after `key_import` freed it"
    );
    assert!(f
        .why
        .contains("`key_import` frees `s->key` when it returns -1"));
    let a = r.assumption(&f.assumption).unwrap();
    assert_eq!(
        (short(&a.holder), a.status),
        ("key_free", Status::Mismatched)
    );
}

#[test]
fn going_on_after_a_failure_that_freed_is_strong() {
    let r = scan("freed_on_failure.c");
    for caller in [
        "request_goes_on",
        "send_lines_anyway",
        "open_store_and_clean_up",
    ] {
        let f = by(&r, caller);
        assert!(f.confidence >= 0.7, "{caller}: {}", f.confidence);
    }
}

#[test]
fn what_many_functions_seem_to_do_wrong_is_not_strong() {
    let r = scan("many_holders.c");
    assert_eq!(r.findings.len(), 15);
    for f in &r.findings {
        let strong = f.classification == Classification::StrongCandidate;
        assert_eq!(strong, !f.violator.contains("many"), "{f:#?}");
    }
}
