//! `fracture graph` on a scan of the example project.

use serde_json::Value;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fracture(dir: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_fracture"));
    command.current_dir(dir).args(args).output().unwrap()
}

/// Scans a C file or directory of this repository in a directory of its own.
fn scanned(test: &str, source: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("graph")
        .join(test);
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(source);
    let out = fracture(&dir, &["scan", source.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    dir
}

fn text(out: &Output) -> &str {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::str::from_utf8(&out.stdout).unwrap()
}

fn json(dir: &Path, args: &[&str]) -> Value {
    serde_json::from_str(text(&fracture(dir, args))).unwrap()
}

fn all<'a>(graph: &'a Value, list: &str, field: &str) -> BTreeSet<&'a str> {
    let items = graph[list].as_array().unwrap().iter();
    items.map(|x| x[field].as_str().unwrap()).collect()
}

#[test]
fn the_graph_has_every_kind_and_no_loose_ends() {
    let dir = scanned("kinds", "examples/noted");
    let graph = json(&dir, &["graph"]);
    let nodes = "assumption component finding function guarantee object";
    assert_eq!(all(&graph, "nodes", "kind"), nodes.split(' ').collect());
    let edges =
        "about assumes blames contains depends_on flows_to informs provides satisfies violates";
    assert_eq!(all(&graph, "edges", "kind"), edges.split(' ').collect());
    let ids = all(&graph, "nodes", "id");
    assert_eq!(ids.len(), graph["nodes"].as_array().unwrap().len());
    assert!(all(&graph, "edges", "from").is_subset(&ids));
    assert!(all(&graph, "edges", "to").is_subset(&ids));
    let has = |from: &str, kind: &str, to: &str| {
        let edges = graph["edges"].as_array().unwrap();
        assert!(
            edges
                .iter()
                .any(|e| e["from"] == from && e["kind"] == kind && e["to"] == to),
            "{from} {kind} {to}"
        );
    };
    has("component:users.c", "contains", "function:user_find");
    has("function:session_quota", "depends_on", "function:user_find");
    has("component:session.c", "depends_on", "component:users.c");
}

#[test]
fn around_keeps_only_the_neighbourhood() {
    let dir = scanned("around", "examples/noted");
    let whole = json(&dir, &["graph"]);
    let near = json(&dir, &["graph", "--around", "user_find", "--depth", "1"]);
    let (whole, ids) = (all(&whole, "nodes", "id").len(), all(&near, "nodes", "id"));
    assert!(ids.contains("function:user_find") && ids.contains("function:session_quota"));
    assert!(!ids.contains("function:conn_hang_up"));
    assert!(ids.len() * 3 < whole, "{} of {whole}", ids.len());
    let none = fracture(&dir, &["graph", "--around", "no_such_name"]);
    assert_eq!(none.status.code(), Some(2));
}

#[test]
fn a_trace_crosses_functions_and_ends_at_the_finding() {
    let dir = scanned("trace", "examples/noted");
    let saved = std::fs::read(dir.join(".fracture/scan.json")).unwrap();
    let result: Value = serde_json::from_slice(&saved).unwrap();
    let findings = result["findings"].as_array().unwrap();
    let f = findings
        .iter()
        .find(|f| f["family"] == "signal-context")
        .unwrap();
    let steps = f["path"].as_array().unwrap().iter();
    let functions: BTreeSet<_> = steps.map(|s| s["func"].as_str().unwrap()).collect();
    assert!(functions.len() >= 3, "{functions:?}");
    let (id, assumption) = (f["id"].as_str().unwrap(), f["assumption"].as_str().unwrap());
    for start in [id, assumption] {
        let out = fracture(&dir, &["graph", "--trace", start]);
        let out = text(&out);
        assert!(
            out.starts_with(&format!("Assumption {assumption} ")),
            "{out}"
        );
        assert!(out.contains("\nGuarantee G") && out.contains(&format!("\nFinding {id} ")));
        let finding = &out[out.find("\nFinding").unwrap()..];
        assert!(functions.iter().all(|n| finding.contains(n)), "{finding}");
    }
    let none = fracture(&dir, &["graph", "--trace", "A0"]);
    assert_eq!(none.status.code(), Some(2));
}

#[test]
fn dot_output_is_quoted() {
    let dir = scanned("dot", "examples/noted");
    let out = fracture(&dir, &["graph", "--format", "dot"]);
    let out = text(&out);
    assert!(out.starts_with("digraph fracture {\n") && out.ends_with("}\n"));
    assert!(
        out.contains("\"component:session.c\" -> \"component:users.c\" [label=\"depends on\"];")
    );
    for line in out.lines() {
        let open = line
            .replace("\\\\", "")
            .replace("\\\"", "")
            .matches('"')
            .count();
        assert!(open % 2 == 0, "{line}");
    }
}
