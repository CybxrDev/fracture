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
    assert!(
        text.contains("`user` assumes `get` does not return NULL (/p/a.c:"),
        "{text}"
    );
    assert!(text.contains("guaranteed: `get` may return NULL"), "{text}");
    assert!(
        text.contains("1 findings; 2 functions in 1 files"),
        "{text}"
    );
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
