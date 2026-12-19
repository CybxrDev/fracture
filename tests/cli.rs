//! The command line on hand-built FIR, without the C frontend.

use fracture::ir::Expr;
use fracture::scan::ScanResult;
use fracture::testkit::*;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A fresh working directory holding one FIR file with one mismatch.
fn project(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cli")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let u = unit("/p/a.c")
        .with(func("get", ptr()).param("k", int_ty()).body(vec![
            if_(param("k"), vec![ret(Expr::Null)], vec![]),
            ret(addr(global("g"))),
        ]))
        .with(func("user", int_ty()).body(vec![
            call(Some(local("p")), "get", vec![int(1)]),
            call(Some(local("q")), "make", vec![]),
            ret(bin("+", deref(local("p")), deref(local("q")))),
        ]));
    let text = serde_json::to_vec(&u).unwrap();
    std::fs::write(dir.join("a.fir.json"), text).unwrap();
    dir
}

fn fracture(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(dir)
        .env("FRACTURE_CLANG", dir.join("missing"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn scan_prints_and_saves_the_same_result() {
    let dir = project("json");
    let out = fracture(&dir, &["analyze", "--json", "a.fir.json"]);
    assert!(out.status.success());
    let printed: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(printed.findings.len(), 1);
    let saved = ScanResult::load(&dir).unwrap();
    assert_eq!(saved.findings[0].id, printed.findings[0].id);
    assert_eq!(saved.assumptions.len(), printed.assumptions.len());
}

#[test]
fn listing_shows_both_sides() {
    let dir = project("listing");
    let out = fracture(&dir, &["scan", "."]);
    let text = String::from_utf8(out.stdout).unwrap();
    for part in [
        "`user` assumes `get` does not return NULL",
        "`user` at /p/a.c:",
        "`get` may return NULL",
        "1 findings in 1 groups; 2 functions in 1 files",
    ] {
        assert!(text.contains(part), "{text}");
    }
}

#[test]
fn filters_narrow_the_output_and_not_the_saved_scan() {
    let dir = project("filters");
    let full: ScanResult = {
        let out = fracture(&dir, &["scan", "--json", "a.fir.json"]);
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let cases: [(&[&str], usize); 6] = [
        (&["--focus", "user"], 1),
        (&["--focus", "elsewhere"], 0),
        (&["--min-confidence", "0.01"], 1),
        (&["--min-confidence", "1"], 0),
        (&["--family", "nullness"], 1),
        (&["--limit", "1"], 1),
    ];
    for (args, want) in cases {
        let out = fracture(&dir, &[&["scan", "--json", "a.fir.json"], args].concat());
        assert_eq!(out.status.code(), Some(0), "{args:?}");
        let shown: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(shown.findings.len(), want, "{args:?}");
        let saved = ScanResult::load(&dir).unwrap();
        for r in [&shown, &saved].iter().filter(|r| !r.findings.is_empty()) {
            let (a, b) = (&r.findings[0], &full.findings[0]);
            assert_eq!((&a.id, a.confidence), (&b.id, b.confidence), "{args:?}");
        }
        assert_eq!(saved.findings.len(), 1, "{args:?}");
    }
}

#[test]
fn a_scan_can_fail_on_findings() {
    let dir = project("fail");
    let code = |args: &[&str]| fracture(&dir, args).status.code();
    assert_eq!(code(&["scan", "."]), Some(0));
    assert_eq!(code(&["scan", "--fail-on", "potential", "."]), Some(1));
    assert_eq!(code(&["scan", "--fail-on", "verified", "."]), Some(0));
    assert_eq!(code(&["scan", "--min-confidence", "2", "."]), Some(2));
}

#[test]
fn a_model_file_describes_unknown_functions() {
    let dir = project("model");
    let model = "[[fn]]\nnames = ['make']\nreturns_null = 'ordinary'\n";
    std::fs::write(dir.join("m.toml"), model).unwrap();
    let out = fracture(&dir, &["scan", "--json", "--model", "m.toml", "a.fir.json"]);
    let r: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r.findings.len(), 2);
}

#[test]
fn a_missing_frontend_is_a_clear_error() {
    let dir = project("frontend");
    std::fs::write(dir.join("x.c"), "int x;").unwrap();
    let out = fracture(&dir, &["scan", "x.c"]);
    assert_eq!(out.status.code(), Some(2));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("FRACTURE_CLANG"), "{text}");
}
