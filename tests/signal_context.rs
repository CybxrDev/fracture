//! Checks what the fixtures' line markers cannot: how findings are ranked,
//! told apart and explained.

use fracture::contract::*;
use fracture::scan::ScanResult;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

fn scan(fixture: &str) -> ScanResult {
    let case = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/signal-context")
        .join(fixture);
    // Tests run in parallel and some share a fixture: each scan gets its own directory.
    static SCANS: AtomicU32 = AtomicU32::new(0);
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("signal-context")
        .join(SCANS.fetch_add(1, Ordering::Relaxed).to_string());
    std::fs::create_dir_all(&work).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", "signal-context"])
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

/// Findings about one handler, best first.
fn about<'a>(r: &'a ScanResult, handler: &str) -> Vec<&'a Finding> {
    let is_about = |f: &&Finding| match &r.assumption(&f.assumption).unwrap().subject {
        Subject::Context { func } => func.rsplit("::").next() == Some(handler),
        _ => false,
    };
    r.findings.iter().filter(is_about).collect()
}

fn one<'a>(r: &'a ScanResult, handler: &str) -> &'a Finding {
    match about(r, handler)[..] {
        [f] => f,
        ref all => panic!("{} findings about {handler}", all.len()),
    }
}

#[test]
fn confidence_follows_the_danger() {
    let r = scan("strength.c");
    let c = |h| one(&r, h).confidence;
    assert_eq!(c("exposed"), 1.0);
    assert!(c("ending") < c("exposed") && c("ending") >= 0.7);
    assert!(c("crashed") < 0.7);
    assert!(c("flagged") < c("ending"));
    assert!(c("exits") < 0.7);
    assert!(c("formats") < c("exits"));
    // The handler can never interrupt the allocator.
    for h in ["masked", "brief", "replaced"] {
        assert!(c(h) < 0.3, "{h}: {:?}", one(&r, h).factors);
    }
}

#[test]
fn unblocking_exposes_the_handler_again() {
    let r = scan("masks.c");
    // SIGUSR1 can arrive during malloc, SIGUSR2 cannot.
    let usr1 = one(&r, "on_usr1");
    assert_eq!(usr1.confidence, 1.0);
    // The signal is known although the handler is chosen at run time.
    assert!(usr1.path[0].note.contains("for signal"));
    assert!(one(&r, "on_usr2").confidence < 0.3);
    assert!(one(&r, "on_hup").confidence < 0.3);
}

#[test]
fn dangers_of_one_handler_are_separate_findings() {
    let r = scan("paths.c");
    let both = about(&r, "on_term");
    let titles: Vec<_> = both.iter().map(|f| f.title.as_str()).collect();
    assert_eq!(
        titles,
        [
            "signal handler `on_term` calls `pthread_mutex_lock`, which takes or changes a lock",
            "signal handler `on_term` calls `puts`, which uses stdio buffers and locks",
        ]
    );
    assert_eq!(both[0].assumption, both[1].assumption);
    assert_ne!(both[0].id, both[1].id);
    // Both ways to syslog and the call to free are all about the heap.
    assert_eq!(about(&r, "on_usr2").len(), 1);
}

#[test]
fn the_whole_path_is_shown() {
    let r = scan("paths.c");
    let f = one(&r, "on_alarm");
    assert_eq!(
        f.title,
        "signal handler `on_alarm` calls `syslog` through `emit_syslog`, which uses the heap"
    );
    let steps: Vec<_> = f
        .path
        .iter()
        .map(|e| e.func.rsplit("::").next().unwrap())
        .collect();
    assert_eq!(
        steps,
        [
            "main",
            "on_alarm",
            "log_event",
            "write_entry",
            "emit_syslog",
            "main"
        ]
    );
    assert!(f.path[0].note.contains("SIGALRM"));
    assert!(f.path[3].note.contains("function pointer"));
}

#[test]
fn safe_handlers_are_recorded_as_satisfied() {
    let r = scan("safe.c");
    assert_eq!(r.assumptions.len(), 5);
    for a in &r.assumptions {
        assert_eq!(a.status, Status::Satisfied, "{}", a.statement);
        assert_eq!(a.guarantees.len(), 1);
    }
}

#[test]
fn every_way_of_registering_counts_as_installed() {
    let r = scan("registration.c");
    for h in [
        "on_int",
        "on_term",
        "on_hup",
        "on_quit",
        "on_table",
        "on_struct",
    ] {
        assert_eq!(one(&r, h).confidence, 1.0, "{h}");
    }
    let hup = one(&r, "on_hup");
    assert!(hup.path[0].note.contains("SIGHUP"));
    assert!(hup.path[1].func.ends_with("install"));
}

#[test]
fn a_jump_out_of_a_timeout_shows_what_it_cuts_off() {
    let r = scan("jump_queue.c");
    let found = about(&r, "too_slow");
    assert_eq!(found.len(), 1);
    let f = found[0];
    assert!(
        f.title.contains("run by signal handler `tick`"),
        "{}",
        f.title
    );
    assert!(f.title.contains("`realloc`"), "{}", f.title);
    let notes: Vec<&str> = f.path.iter().map(|e| e.note.as_str()).collect();
    assert!(notes[0].starts_with("saves the state"), "{notes:?}");
    assert!(
        notes.last().unwrap().starts_with("jumps back to `collect`"),
        "{notes:?}"
    );
}

#[test]
fn a_flag_that_can_put_it_off_makes_it_weaker() {
    let r = scan("flag.c");
    assert!(about(&r, "says_so").is_empty());
    assert!(one(&r, "puts_it_off").confidence < 0.7);
    assert!(one(&r, "says_so_too_late").confidence >= 0.7);
}
