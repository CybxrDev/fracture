//! Runs every family on its C fixtures, through the real frontend and CLI.
//!
//! `tests/fixtures/<family>/` holds one C file per case, or a directory of
//! files forming one program. A comment `// EXPECT: <family>` marks the line
//! of an assumption that must be reported; every other report is an error.
//! Set `FRACTURE_FIXTURES=<family>[/<case>]` to run only some.

use fracture::contract::Family;
use fracture::scan::ScanResult;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn sorted(dir: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let mut out: Vec<PathBuf> = entries.map(|e| e.unwrap().path()).collect();
    out.sort();
    out
}

/// `file name:line` of each expectation.
fn expectations(file: &Path, family: Family) -> BTreeSet<String> {
    let text = std::fs::read_to_string(file).unwrap();
    let mut out = BTreeSet::new();
    for (line, n) in text.lines().zip(1..) {
        let Some((_, names)) = line.split_once("// EXPECT:") else {
            continue;
        };
        for name in names.split_whitespace() {
            let f: Family = name
                .parse()
                .unwrap_or_else(|e| panic!("{}:{n}: {e}", file.display()));
            assert_eq!(f, family, "{}:{n}: wrong directory", file.display());
        }
        out.insert(at(file, n));
    }
    out
}

fn at(file: &Path, line: u32) -> String {
    format!("{}:{line}", file.file_name().unwrap().to_string_lossy())
}

fn scan(case: &Path, family: Family) -> ScanResult {
    let name = case.file_stem().unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("fixtures")
        .join(family.name())
        .join(name);
    std::fs::create_dir_all(&work).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json", "--family", family.name()])
        .arg(case)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "scan of {} failed: {}",
        case.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(work.join(".fracture/scan.json").is_file());
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn fixtures() {
    if let Err(e) = fracture::frontend::locate() {
        panic!("the fixtures need the C frontend: {e}");
    }
    let only = std::env::var("FRACTURE_FIXTURES").unwrap_or_default();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let mut problems = vec![];
    let mut ran = 0;
    for dir in sorted(&root) {
        let name = dir.file_name().unwrap().to_str().unwrap().to_string();
        let family: Family = name.parse().unwrap();
        for case in sorted(&dir) {
            let label = format!("{name}/{}", case.file_stem().unwrap().to_string_lossy());
            if !label.starts_with(&only) {
                continue;
            }
            ran += 1;
            let files = if case.is_dir() {
                sorted(&case)
            } else {
                vec![case.clone()]
            };
            let want: BTreeSet<String> =
                files.iter().flat_map(|f| expectations(f, family)).collect();
            let result = scan(&case, family);
            for u in &result.units {
                if !u.diagnostics.is_empty() {
                    problems.push(format!("{label}: does not compile: {}", u.diagnostics[0]));
                }
            }
            let mut got = BTreeSet::new();
            for f in &result.findings {
                let a = result.assumption(&f.assumption).unwrap();
                let place = at(Path::new(&a.loc.file), a.loc.line);
                if !want.contains(&place) {
                    problems.push(format!("{label}: unexpected at {place}: {}", f.title));
                }
                got.insert(place);
            }
            for missing in want.difference(&got) {
                problems.push(format!("{label}: nothing reported at {missing}"));
            }
        }
    }
    assert!(ran > 0, "no fixture matches `{only}`");
    assert!(problems.is_empty(), "\n{}", problems.join("\n"));
}
