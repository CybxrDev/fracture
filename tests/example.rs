//! The example project reports exactly the findings it promises.

use fracture::contract::Family;
use fracture::scan::ScanResult;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

#[test]
fn the_example_reports_what_it_promises() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/noted");
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join("example");
    std::fs::create_dir_all(&work).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_fracture"))
        .current_dir(&work)
        .args(["scan", "--json"])
        .arg(&example)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{errors}");
    let result: ScanResult = serde_json::from_slice(&output.stdout).unwrap();

    let text = std::fs::read_to_string(example.join("expected.txt")).unwrap();
    let expected: Vec<(Family, Vec<&str>)> = text
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| {
            let mut words = l.split_whitespace();
            (words.next().unwrap().parse().unwrap(), words.collect())
        })
        .collect();
    let families: BTreeSet<Family> = expected.iter().map(|(f, _)| *f).collect();
    assert_eq!(families.len(), Family::ALL.len(), "one mismatch per family");

    let mut met = BTreeSet::new();
    for f in &result.findings {
        let line = expected.iter().position(|(family, words)| {
            *family == f.family && words.iter().all(|w| f.title.contains(w))
        });
        met.insert(line.unwrap_or_else(|| panic!("not promised: {}", f.title)));
        let files: BTreeSet<_> = f.path.iter().map(|e| &e.loc.file).collect();
        assert!(files.len() > 1, "all in one file: {}", f.title);
    }
    for (i, line) in expected.iter().enumerate() {
        assert!(met.contains(&i), "missing: {line:?}");
    }
}
