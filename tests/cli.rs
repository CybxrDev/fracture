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
        ]))
        .with(func("idle", void()).body(vec![ret_void()]));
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
        "1 finding in 1 group; 3 functions in 1 file; 2 assumptions",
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
        (&["--focus", "idle"], 0),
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

/// FIR with one function, changed by hand.
fn write_fir(dir: &Path, name: &str, change: impl FnOnce(&mut serde_json::Value)) {
    let u = unit("/p/other.c").with(func("other", int_ty()).body(vec![
        if_(global("g"), vec![call(None, "x", vec![])], vec![]),
        ret(int(0)),
    ]));
    let mut json = serde_json::to_value(&u).unwrap();
    change(&mut json);
    std::fs::write(dir.join(name), json.to_string()).unwrap();
}

#[test]
fn fir_that_cannot_be_used_costs_one_file() {
    let dir = project("bad-fir");
    std::fs::write(dir.join("cut.fir.json"), "{\"fir_version\": 1,").unwrap();
    write_fir(&dir, "version.fir.json", |u| u["fir_version"] = 99.into());
    write_fir(&dir, "entry.fir.json", |u| {
        u["functions"][0]["entry"] = 9.into()
    });
    write_fir(&dir, "target.fir.json", |u| {
        u["functions"][0]["blocks"][0]["term"]["then"] = 77.into()
    });
    write_fir(&dir, "order.fir.json", |u| {
        u["functions"][0]["blocks"][1]["id"] = 0.into()
    });
    write_fir(&dir, "empty.fir.json", |u| {
        u["functions"][0]["blocks"] = serde_json::json!([])
    });
    let out = fracture(&dir, &["scan", "--json", "."]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let r: ScanResult = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!((r.units.len(), r.findings.len()), (1, 1));
    let about = |name: &str| {
        let f = r.failed.iter().find(|f| f.file.ends_with(name)).unwrap();
        f.reason.as_str()
    };
    assert_eq!(r.failed.len(), 6);
    assert!(about("cut.fir.json").contains("EOF"), "{:?}", r.failed);
    assert!(about("version.fir.json").contains("99"));
    assert!(
        about("target.fir.json").contains("`other`") && about("target.fir.json").contains("77")
    );
    for name in ["entry.fir.json", "order.fir.json", "empty.fir.json"] {
        assert!(about(name).contains("`other`"), "{:?}", r.failed);
    }

    // Nothing left is an error.
    let out = fracture(&dir, &["scan", "cut.fir.json"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cut.fir.json"));
}

#[test]
fn damaged_files_do_not_cost_a_scan() {
    let dir = project("damaged");
    std::fs::create_dir(dir.join(".fracture")).unwrap();
    let verified = dir.join(".fracture/verified.json");
    std::fs::write(&verified, "{\"rec").unwrap();
    let out = fracture(&dir, &["scan", "."]);
    let text = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(
        text.contains("verified.json") && text.contains("remove"),
        "{text}"
    );
    assert_eq!(ScanResult::load(&dir).unwrap().findings.len(), 1);
    std::fs::remove_file(&verified).unwrap();
    assert_eq!(fracture(&dir, &["report"]).status.code(), Some(0));

    // Written under another name first, and nothing of that is left.
    let left = std::fs::read_dir(dir.join(".fracture")).unwrap();
    let left: Vec<_> = left.map(|e| e.unwrap().file_name()).collect();
    assert_eq!(left, ["scan.json"]);

    std::fs::write(dir.join(".fracture/scan.json"), "{\"version\": 1").unwrap();
    let out = fracture(&dir, &["report"]);
    let text = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(2));
    assert!(text.contains("run `fracture scan` again"), "{text}");
}

#[test]
fn a_focus_that_names_nothing_is_an_error() {
    let dir = project("focus");
    let run = |args: &[&str]| {
        let out = fracture(&dir, args);
        let text = String::from_utf8_lossy(&out.stderr).into_owned();
        (out.status.code().unwrap(), text)
    };
    assert_eq!(run(&["scan", "."]).0, 0);
    // No finding is about `idle`, but it was scanned.
    for name in ["user", "idle", "a.c", "/p/a.c", "/p"] {
        for command in [&["scan", "."][..], &["report"]] {
            let (code, text) = run(&[command, &["--focus", name]].concat());
            assert_eq!(code, 0, "{name}: {text}");
        }
    }
    for command in [&["scan", "."][..], &["report"]] {
        let args = ["--focus", "user", "--focus", "usr", "--fail-on", "strong"];
        let (code, text) = run(&[command, &args].concat());
        assert_eq!(code, 2, "{text}");
        assert!(text.contains("`usr`"), "{text}");
    }
}
