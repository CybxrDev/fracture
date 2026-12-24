//! Checks what the fixtures' line markers cannot: how findings are ranked,
//! which kind of mistake they name, and the path they show.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;

fn scan(fixture: &str) -> ScanResult {
    let case = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/trust-boundary")
        .join(fixture);
    // Tests run at the same time, some on the same fixture.
    let test = std::thread::current().name().unwrap().to_string();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("trust-boundary")
        .join(test)
        .join(fixture);
    std::fs::create_dir_all(&work).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "trust-boundary"])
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

/// The only finding whose assumption is held by this function.
fn held_by<'a>(r: &'a ScanResult, holder: &str) -> &'a Finding {
    let found: Vec<&Finding> = r
        .findings
        .iter()
        .filter(|f| {
            let id = &r.assumption(&f.assumption).unwrap().holder;
            id.rsplit("::").next() == Some(holder)
        })
        .collect();
    match found[..] {
        [f] => f,
        ref all => panic!("{} findings held by {holder}", all.len()),
    }
}

fn has_factor(f: &Finding, name: &str) -> bool {
    f.factors.iter().any(|x| x.name == name)
}

#[test]
fn missing_source_bound_is_an_over_read() {
    let r = scan("decode.c");
    let f = held_by(&r, "echo");
    assert_eq!(f.cwe, Some(125));
    assert!(f.why.contains("over-read, not an overflow"), "{}", f.why);
    assert_eq!(f.classification, Classification::StrongCandidate);
    let f = held_by(&r, "walked");
    assert_eq!(f.cwe, Some(787));
    assert!(f.why.contains("overflow the destination"), "{}", f.why);
    let r = scan("structures.c");
    assert_eq!(held_by(&r, "send_back").cwe, Some(125));
}

#[test]
fn weak_bounds_are_told_apart() {
    let r = scan("bounds.c");
    let c = |h| held_by(&r, h).confidence;
    let reason = |h, name| assert!(has_factor(held_by(&r, h), name), "{:?}", held_by(&r, h));
    reason("unchecked", "no bound at all");
    reason("against_something_else", "compared with something else");
    reason("against_too_much", "the limit exceeds the buffer");
    reason("can_wrap", "the check can wrap");
    reason("two_lengths", "the check can wrap");
    reason("only_the_upper_side", "only the upper side is checked");
    reason("allocation_wraps", "the size can wrap");
    reason("reserved", "tested in a callee");
    assert_eq!(held_by(&r, "only_the_upper_side").cwe, Some(195));
    assert_eq!(held_by(&r, "allocation_wraps").cwe, Some(190));
    assert!(c("unchecked") > c("can_wrap") && c("can_wrap") >= 0.7);
    assert!(c("against_something_else") < 0.7);
    assert!(c("reserved") < c("against_something_else"));
}

#[test]
fn data_is_followed_through_fields_of_a_structure() {
    let r = scan("across_files");
    let f = held_by(&r, "body");
    assert_eq!(f.violator, "net.c::pull");
    let funcs: Vec<&str> = f.path.iter().map(|e| e.func.as_str()).collect();
    assert_eq!(funcs.first(), Some(&"net.c::pull"));
    assert!(funcs.contains(&"fill") && funcs.contains(&"header"));
    assert_eq!(funcs.last(), Some(&"body"));
    // The function itself filled the structure: no detour through others.
    let r = scan("bounds.c");
    let f = held_by(&r, "against_too_much");
    assert!(f.path[1..].iter().all(|e| e.func == "against_too_much"));
}

#[test]
fn sufficient_bounds_are_recorded_as_guarantees() {
    let r = scan("bounds.c");
    let a = r
        .assumptions
        .iter()
        .find(|a| a.holder == "against_the_destination")
        .unwrap();
    assert_eq!(a.status, Status::Satisfied);
    let by: Vec<_> = a
        .guarantees
        .iter()
        .map(|g| &r.guarantee(g).unwrap().predicate)
        .collect();
    assert!(by
        .iter()
        .any(|p| matches!(p, Predicate::Bounded { by: Some(b) } if b == "sizeof dst")));
}

#[test]
fn an_empty_argument_list_is_a_case_of_its_own() {
    let r = scan("argc_loop.c");
    let f = held_by(&r, "main");
    assert!(has_factor(f, "only with an empty argument list"));
    assert_eq!(f.violator, "execve");
    assert!(f.why.contains("empty argument list"));
    let r = scan("argc_safe.c");
    assert!(r.assumptions.iter().any(|a| a.status == Status::Satisfied));
}

#[test]
fn scanning_twice_gives_the_same_result() {
    let text = |r: ScanResult| serde_json::to_string(&r.findings).unwrap();
    assert_eq!(text(scan("structures.c")), text(scan("structures.c")));
}

#[test]
fn a_decoded_length_is_traced_to_where_the_bytes_come_from() {
    let r = scan("origins.c");
    let traced = held_by(&r, "answer");
    let unknown = held_by(&r, "answer_unknown");
    assert!(has_factor(
        unknown,
        "looks like external data, being decoded from bytes"
    ));
    assert!(traced.confidence >= unknown.confidence + 0.1, "{traced:?}");
    assert_eq!(traced.violator, "origins.c::socket_pull");
    assert!(traced.title.contains("from the network"));
    let first = &traced.path[0];
    assert!(first.func.ends_with("socket_pull") && first.note.contains("`recv`"));
    assert!(traced.path.iter().any(|e| e.func == "fill"));
}

#[test]
fn distance_makes_a_finding_less_certain() {
    // The same steps within one file and across five.
    let r = scan("distance.c");
    let (near, far) = (held_by(&r, "near"), held_by(&r, "far"));
    assert_eq!(near.classification, Classification::StrongCandidate);
    assert!(far.confidence < near.confidence);
    let r = scan("distance_files");
    let across = held_by(&r, "far");
    assert!(across.confidence < far.confidence - 0.1, "{across:?}");
}

#[test]
fn a_path_stays_with_the_object_that_holds_the_input() {
    // `prepare` fills a record of the same type, for sending.
    let r = scan("embedded.c");
    let f = held_by(&r, "echo");
    assert_eq!(f.violator, "receive");
    assert!(f.path.iter().all(|e| e.func != "prepare"), "{:?}", f.path);
    // The input is kept in an object of the function itself.
    let r = scan("objects.c");
    let f = held_by(&r, "input_region");
    assert_eq!(f.violator, "input_region");
    assert!(f.path.iter().all(|e| e.func == "input_region"));
}

#[test]
fn a_length_that_never_fits_does_not_need_a_known_source() {
    let r = scan("never_fits.c");
    let f = held_by(&r, "to_node");
    assert!(has_factor(f, "even the smallest value is too large"));
    assert_eq!(f.classification, Classification::StrongCandidate);
}

#[test]
fn each_reader_is_shown_the_writer_next_to_it() {
    let r = scan("protocols.c");
    for (reader, writer) in [("a_answer", "a_record"), ("b_answer", "b_record")] {
        let f = held_by(&r, reader);
        assert_eq!(f.violator.rsplit("::").next(), Some(writer));
        assert_eq!(f.path[0].func.rsplit("::").next(), Some(writer));
    }
}

#[test]
fn a_repeated_read_has_the_bound_of_the_first_and_no_more() {
    let r = scan("repeated_reads.c");
    let f = held_by(&r, "below_the_header");
    assert!(has_factor(f, "only the upper side is checked"), "{f:?}");
    let f = held_by(&r, "received_again");
    assert!(has_factor(f, "no bound at all"), "{f:?}");
}

#[test]
fn a_position_that_grows_with_the_input() {
    let r = scan("growing.c");
    let f = held_by(&r, "word");
    assert_eq!(f.cwe, Some(787));
    assert_eq!(f.classification, Classification::StrongCandidate);
    assert!(f.title.contains("its 64 elements"), "{}", f.title);
    // The other writer shows that the limit is known: it is a guarantee, but
    // not one for this write.
    let f = held_by(&r, "take");
    assert!(has_factor(f, "the position is compared elsewhere"));
    assert!(f.guarantees.len() > 1);
    let limited = r.assumptions.iter().find(|a| a.holder == "word_limited");
    assert_eq!(limited.unwrap().status, Status::Satisfied);
}

#[test]
fn limits_that_do_not_limit() {
    let r = scan("below_zero.c");
    assert_eq!(held_by(&r, "pairs").cwe, Some(191));
    let r = scan("late_check.c");
    let f = held_by(&r, "cells");
    assert_eq!(f.cwe, Some(190));
    assert_eq!(f.classification, Classification::StrongCandidate);
    // Nobody is known to choose the number: not enough for a strong finding.
    let r = scan("entries.c");
    let f = held_by(&r, "name_of");
    assert_eq!(f.cwe, Some(131));
    assert_eq!(f.classification, Classification::PotentialIssue);
}
