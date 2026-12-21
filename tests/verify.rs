//! `fracture verify` from scan to verdict, on small programs built here. They
//! run in Fracture's own sandbox. Needs macOS.
#![cfg(target_os = "macos")]

use fracture::contract::{Classification, Family, Finding};
use fracture::scan::ScanResult;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const REPO: &str = env!("CARGO_MANIFEST_DIR");

/// A working directory with a scanned program in `src`.
struct Project {
    dir: PathBuf,
}

impl Project {
    fn new(name: &str) -> Project {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("verify")
            .join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        Project { dir }
    }

    /// The example project, with a driver in place of its `main.c`. The scan
    /// sees `main.c` and not the driver.
    fn noted(name: &str, sanitizer: &str) -> Project {
        let p = Project::new(name);
        for e in std::fs::read_dir(Path::new(REPO).join("examples/noted")).unwrap() {
            let e = e.unwrap();
            std::fs::copy(e.path(), p.dir.join("src").join(e.file_name())).unwrap();
        }
        p.scan();
        let main = p.dir.join("src/main.c");
        let kept = std::fs::read(&main).unwrap();
        std::fs::remove_file(&main).unwrap();
        let driver = Path::new(REPO).join("tests/verify/noted_driver.c");
        p.build(sanitizer, &[&driver]);
        // As it was, date included.
        std::fs::write(&main, kept).unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH;
        let file = std::fs::File::options().write(true).open(&main).unwrap();
        file.set_modified(old).unwrap();
        p
    }

    fn more(name: &str, sanitizer: &str) -> Project {
        Project::of("more.c", name, sanitizer)
    }

    /// One file of `tests/verify`.
    fn of(file: &str, name: &str, sanitizer: &str) -> Project {
        let p = Project::new(name);
        let source = Path::new(REPO).join("tests/verify").join(file);
        std::fs::copy(source, p.dir.join("src").join(file)).unwrap();
        p.scan();
        p.build(sanitizer, &[]);
        p
    }

    /// Builds `src/*.c` as `prog`.
    fn build(&self, sanitizer: &str, more: &[&Path]) {
        let sources = std::fs::read_dir(self.dir.join("src")).unwrap();
        let sources = sources.map(|e| e.unwrap().path());
        let out = Command::new("cc")
            .current_dir(&self.dir)
            .args(["-g", "-w", "-Isrc", "-o", "prog"])
            .args((!sanitizer.is_empty()).then(|| format!("-fsanitize={sanitizer}")))
            .args(sources.filter(|p| p.extension().is_some_and(|e| e == "c")))
            .args(more)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn fracture(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_fracture"))
            .current_dir(&self.dir)
            .args(args)
            .output()
            .unwrap()
    }

    fn scan(&self) -> ScanResult {
        let out = self.fracture(&["scan", "--json", "src"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    }

    /// The finding whose title has all these words, as `report` shows it.
    fn finding(&self, family: Family, words: &[&str]) -> Finding {
        let out = self.fracture(&["report", "--json"]);
        let r: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
        let wanted = |f: &Finding| f.family == family && words.iter().all(|w| f.title.contains(w));
        r.findings
            .into_iter()
            .find(wanted)
            .expect("the finding exists")
    }

    fn verify(&self, f: &Finding, args: &[&str]) -> (Option<i32>, String) {
        let out = self.fracture(&[&["verify", &f.id], args].concat());
        let text = [out.stdout, out.stderr].concat();
        (
            out.status.code(),
            String::from_utf8_lossy(&text).into_owned(),
        )
    }

    #[track_caller]
    fn verifies(&self, family: Family, words: &[&str], args: &[&str]) -> Finding {
        let (code, text) = self.verify(&self.finding(family, words), args);
        assert_eq!(code, Some(0), "{text}");
        let f = self.finding(family, words);
        assert_eq!(f.classification, Classification::VerifiedVulnerability);
        assert!(f.verification.is_some());
        f
    }

    /// The run must be refused as support, for this reason.
    #[track_caller]
    fn refuses(&self, family: Family, words: &[&str], args: &[&str], why: &str) {
        let (code, text) = self.verify(&self.finding(family, words), args);
        assert_eq!(code, Some(1), "{text}");
        assert!(text.contains(why), "{text}");
        assert!(self.finding(family, words).verification.is_none());
    }
}

const STORE: (Family, &[&str]) = (Family::Lifetime, &["session_store", "queue_push"]);
const QUOTA: (Family, &[&str]) = (Family::Nullness, &["session_quota", "user_find"]);
const HANDLER: (Family, &[&str]) = (Family::SignalContext, &["session_expired", "malloc"]);

#[test]
fn a_matching_report_verifies_and_an_unrelated_one_does_not() {
    let p = Project::noted("noted", "address");
    let (family, words) = STORE;
    p.refuses(
        family,
        words,
        &["--", "./prog", "other-double-free"],
        "other_double_free",
    );
    p.refuses(
        family,
        words,
        &["--", "./prog", "quota"],
        "this kind of error",
    );
    let f = p.verifies(family, words, &["--", "./prog", "store"]);
    let v = f.verification.unwrap();
    assert_eq!(v.command, ["./prog", "store"]);
    assert!(v.report.contains("double-free"), "{}", v.report);
    assert!(
        v.matched[2].contains("`queue_push` at queue.c:14"),
        "{:?}",
        v.matched
    );

    let (family, words) = QUOTA;
    p.refuses(
        family,
        words,
        &["--", "./prog", "other-quota"],
        "other_quota",
    );
    p.refuses(
        family,
        words,
        &["--", "./prog", "store"],
        "this kind of error",
    );
    p.refuses(family, words, &["--", "./prog", "exit"], "no report");
    // The text of a perfect report, on both outputs.
    p.refuses(family, words, &["--", "./prog", "print"], "no report");
    p.refuses(
        family,
        words,
        &["--timeout", "1", "--", "./prog", "wait"],
        "stopped after 1 s",
    );
    p.verifies(family, words, &["--", "./prog", "quota"]);

    p.verifies(
        Family::TrustBoundary,
        &["session_echo"],
        &["--", "./prog", "echo"],
    );
}

#[test]
fn a_use_after_free_verifies_only_its_own_finding() {
    let p = Project::of("freed.c", "freed", "address");
    let words = &["`first`", "`finish`"];
    for unrelated in ["second", "other"] {
        let args = ["--", "./prog", unrelated];
        p.refuses(
            Family::Lifetime,
            words,
            &args,
            "its stack does not contain `first`",
        );
    }
    p.verifies(Family::Lifetime, words, &["--", "./prog", "first"]);
}

#[test]
fn undefined_behavior_reports_verify_too() {
    let p = Project::noted("undefined", "undefined");
    let (family, words) = QUOTA;
    p.refuses(
        family,
        words,
        &["--", "./prog", "other-quota"],
        "other_quota",
    );
    let f = p.verifies(family, words, &["--", "./prog", "quota"]);
    assert!(f.verification.unwrap().report.contains("null pointer"));
}

#[test]
fn an_unsafe_call_counts_only_in_the_handler() {
    if !cfg!(target_arch = "aarch64") {
        return;
    }
    for (name, sanitizer) in [("handler", ""), ("handler-asan", "address")] {
        let p = Project::noted(name, sanitizer);
        let (family, words) = HANDLER;
        p.refuses(
            family,
            words,
            &["--", "./prog", "no-handler"],
            "handler did not run",
        );
        // The check does not get past a system program.
        let f = p.finding(family, words);
        let (code, text) = p.verify(&f, &["--", "/bin/sh", "-c", "./prog handler"]);
        assert_eq!(code, Some(2));
        assert!(text.contains("could not be loaded"), "{text}");
        let f = p.verifies(family, words, &["--", "./prog", "handler"]);
        let matched = f.verification.unwrap().matched;
        assert!(matched[2].contains("`log_line` at log.c:10"), "{matched:?}");
    }
}

#[test]
fn a_failing_allocation_is_found_by_trying_each() {
    for sanitizer in ["address", "undefined"] {
        let p = Project::more(&format!("alloc-{sanitizer}"), sanitizer);
        let run: &[&str] = &["--fail-alloc", "--", "./prog", "x"];
        let first: &[&str] = &["first_size", "item_new"];
        p.refuses(Family::Nullness, first, &run[1..], "no report");
        let f = p.verifies(Family::Nullness, first, run);
        let tool = f.verification.unwrap().tool;
        assert!(tool.ends_with("with allocation 1 failing"), "{tool}");
        // The second and third are in `item_new` and in `both`.
        let f = p.verifies(Family::Nullness, &["both", "item_new"], run);
        let tool = f.verification.unwrap().tool;
        assert!(tool.ends_with("with allocation 3 failing"), "{tool}");
        // The same function crashes, but one line further down.
        let other: &[&str] = &["both", "lookup"];
        p.refuses(
            Family::Nullness,
            other,
            run,
            "`both` at more.c:38, the finding in",
        );
        p.verifies(Family::Nullness, other, &["--", "./prog", "both"]);
    }
}

#[test]
fn a_race_verifies_a_missing_lock() {
    let p = Project::more("race", "thread");
    let words: &[&str] = &["total_double", "lock"];
    p.refuses(
        Family::SharedState,
        words,
        &["--", "./prog", "x"],
        "no report",
    );
    p.verifies(Family::SharedState, words, &["--", "./prog", "race"]);
}

#[test]
fn a_verification_lasts_until_the_code_changes() {
    let p = Project::noted("lasting", "address");
    let (family, words) = STORE;
    p.verifies(family, words, &["--", "./prog", "store"]);
    let edit = |file: &str, from: &str, to: &str| {
        let path = p.dir.join("src").join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains(from));
        std::fs::write(&path, text.replacen(from, to, 1)).unwrap();
    };
    let verified = || {
        let r = p.scan();
        let f = r.findings.into_iter().find(|f| f.family == family).unwrap();
        assert_eq!(
            p.finding(family, words).verification.is_some(),
            f.verification.is_some()
        );
        f.verification.is_some()
    };
    assert!(verified());
    // Other lines, comments, and code of another function.
    edit("queue.c", "#define SLOTS", "/* moved */\n\n\n#define SLOTS");
    edit("queue.c", "free(n);", "free( n ); /* full */");
    edit(
        "session.c",
        "return user_find(name)->quota;",
        "return user_find(name)->quota + 1;",
    );
    assert!(verified());
    // The function that frees.
    edit("queue.c", "used == SLOTS", "used >= SLOTS");
    assert!(!verified());
    edit("queue.c", "used >= SLOTS", "used == SLOTS");
    assert!(verified());
}

#[test]
fn nothing_runs_unless_it_can_and_may() {
    let p = Project::noted("limits", "address");
    let quota = p.finding(QUOTA.0, QUOTA.1);
    let started = p.dir.join(".fracture/verify/started");
    let fails = |f: &str, args: &[&str], why: &str| {
        let out = p.fracture(&[&["verify", f], args].concat());
        let text = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(2), "{text}");
        assert!(text.contains(why), "{text}");
        assert!(!started.exists());
    };
    fails(&quota.id, &[], "CMD");
    fails("F0", &["--", "./prog"], "no finding");
    let id = p.finding(Family::ReturnDomain, &[]).id;
    fails(&id, &["--", "./prog"], "cannot be verified");
    let id = p.finding(Family::ObjectState, &[]).id;
    fails(&id, &["--", "./prog"], "cannot be verified");

    // A sandbox cannot start inside another one, which stands in here for a
    // system that has none.
    let out = Command::new("/usr/bin/sandbox-exec")
        .args([
            "-p",
            "(version 1)(allow default)(deny file-write* (literal \"/nowhere\"))",
        ])
        .arg(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&p.dir)
        .args(["verify", &quota.id, "--", "./prog", "quota"])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(
        text.contains("nothing was run") && text.contains("--no-sandbox"),
        "{text}"
    );
    assert!(!started.exists());

    // The program tries to create this file.
    let escaped = p.dir.join("escaped");
    let (_, text) = p.verify(&quota, &["--", "./prog", "write"]);
    assert!(text.contains("exit code 7") && !escaped.exists(), "{text}");
    let (_, text) = p.verify(&quota, &["--no-sandbox", "--", "./prog", "write"]);
    assert!(text.contains("exit code 0") && escaped.exists(), "{text}");

    std::fs::remove_file(&started).unwrap();
    let source = p.dir.join("src/session.c");
    let text = std::fs::read(&source).unwrap();
    std::fs::write(&source, text).unwrap();
    fails(&quota.id, &["--", "./prog", "quota"], "scan again");
}
