//! Scanning again: what is compiled again, and that results stay the same.
//! Needs the C frontend.

use std::collections::BTreeMap;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

const LONG_AGO: SystemTime = SystemTime::UNIX_EPOCH;

/// `a.c` and `b.c` share a header, `c.c` has none. Two include directories,
/// of which the first is empty.
fn project(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("rescan")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("first")).unwrap();
    std::fs::create_dir_all(dir.join("second")).unwrap();
    let files = [
        ("second/get.h", "int *get(int k);\n#define KEY 1\n"),
        (
            "a.c",
            "#include <get.h>\nint a(void) { return *get(KEY); }\n",
        ),
        (
            "b.c",
            "#include <get.h>\nstatic int v;\nint *get(int k) { return k ? 0 : &v; }\n",
        ),
        ("c.c", "int broken(void) { return nope; }\n"),
    ];
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    database(&dir, &[]);
    dir
}

/// Writes the compile database; `a.c` gets the extra flags.
fn database(dir: &Path, for_a: &[&str]) {
    let entry = |file: &str| {
        let mut arguments = vec!["cc", "-Ifirst", "-Isecond"];
        arguments.extend(for_a.iter().filter(|_| file == "a.c"));
        arguments.extend(["-c", file]);
        serde_json::json!({"directory": dir, "file": file, "arguments": arguments})
    };
    let entries = ["a.c", "b.c", "c.c"].map(entry);
    let text = serde_json::to_vec(&entries).unwrap();
    std::fs::write(dir.join("compile_commands.json"), text).unwrap();
}

fn scan_with(dir: &Path, frontend: &Path, jobs: &str) -> Vec<u8> {
    let output = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(dir)
        .env("FRACTURE_CLANG", frontend)
        .args(["scan", "--json", "--jobs", jobs, "."])
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{errors}");
    output.stdout
}

fn frontend() -> PathBuf {
    let found = fracture::frontend::locate().expect("these tests need the C frontend");
    found.canonicalize().unwrap()
}

/// The FIR files of the last scan by source file name.
fn fir(dir: &Path) -> BTreeMap<String, PathBuf> {
    let files = std::fs::read_dir(dir.join(".fracture/fir")).unwrap();
    files
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .map(|p| {
            let name = p.file_name().unwrap().to_str().unwrap();
            (name.split_once(".c.").unwrap().0.to_string(), p.clone())
        })
        .collect()
}

/// Scans, checks the result against a scan without a cache, and returns which
/// files were compiled.
fn rescan_with(dir: &Path, frontend: &Path) -> String {
    for path in fir(dir).values() {
        let file = std::fs::File::options().write(true).open(path).unwrap();
        file.set_modified(LONG_AGO).unwrap();
    }
    let warm = scan_with(dir, frontend, "2");
    let made = |p: &PathBuf| {
        let age = p.metadata().unwrap().modified().unwrap();
        age > LONG_AGO + Duration::from_secs(1)
    };
    let compiled = fir(dir).into_iter().filter(|(_, p)| made(p));
    let compiled: Vec<String> = compiled.map(|(name, _)| name).collect();
    std::fs::remove_dir_all(dir.join(".fracture")).unwrap();
    assert!(warm == scan_with(dir, frontend, "2"), "cold differs");
    compiled.join(" ")
}

fn rescan(dir: &Path) -> String {
    rescan_with(dir, &frontend())
}

#[test]
fn only_what_a_change_affects_is_compiled_again() {
    let dir = project("changes");
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).unwrap();
    scan_with(&dir, &frontend(), "2");
    assert_eq!(rescan(&dir), "", "nothing changed");

    write("c.c", "int broken(void) { return 0; }\n");
    assert_eq!(rescan(&dir), "c", "a source");

    write("second/get.h", "int *get(int k);\n#define KEY 0\n");
    assert_eq!(rescan(&dir), "a b", "a header");

    write("first/get.h", "int *get(int k);\n#define KEY 2\n");
    assert_eq!(rescan(&dir), "a b", "a new header that hides another");

    std::fs::remove_file(dir.join("first/get.h")).unwrap();
    assert_eq!(rescan(&dir), "a b", "a header that is gone");

    database(&dir, &["-DOTHER"]);
    assert_eq!(rescan(&dir), "a", "a flag");
    assert_eq!(fir(&dir).len(), 3, "the unit with the old flag is gone");

    // Same size and time, other content.
    let time = dir.join("c.c").metadata().unwrap().modified().unwrap();
    write("c.c", "int broken(void) { return 1; }\n");
    let file = std::fs::File::options().write(true).open(dir.join("c.c"));
    file.unwrap().set_modified(time).unwrap();
    assert_eq!(rescan(&dir), "c", "content, whatever the time says");
}

#[test]
fn another_frontend_compiles_everything_again() {
    let dir = project("frontend");
    let copy = dir.join("fracture-clang");
    std::fs::copy(frontend(), &copy).unwrap();
    scan_with(&dir, &copy, "2");
    assert_eq!(rescan_with(&dir, &copy), "");
    // Bytes after the end of a program do not change what it does.
    let mut bytes = std::fs::read(&copy).unwrap();
    bytes.push(0);
    let other = dir.join("other-clang");
    std::fs::write(&other, bytes).unwrap();
    std::fs::set_permissions(&other, PermissionsExt::from_mode(0o755)).unwrap();
    assert_eq!(rescan_with(&dir, &other), "a b c");
}

#[test]
fn a_damaged_cache_is_not_used() {
    let dir = project("damaged");
    scan_with(&dir, &frontend(), "2");
    std::fs::remove_file(&fir(&dir)["a"]).unwrap();
    let b = fir(&dir)["b"].display().to_string() + ".inputs";
    std::fs::write(b, "").unwrap();
    assert_eq!(rescan(&dir), "a b");
}

#[test]
fn threads_do_not_change_the_result() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/noted");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rescan/threads");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let scan = |jobs: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_fracture"))
            .current_dir(&dir)
            .args(["scan", "--json", "--jobs", jobs])
            .arg(&example)
            .output()
            .unwrap();
        assert!(output.status.success());
        output.stdout
    };
    let one = scan("1");
    assert!(String::from_utf8_lossy(&one).contains("\"findings\""));
    for jobs in ["1", "2", "3", "7"] {
        assert!(one == scan(jobs), "differs with {jobs} jobs");
    }
}
