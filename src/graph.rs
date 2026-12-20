//! The assumption graph, derived from a saved scan.

use crate::contract::*;
use crate::ir::Loc;
use crate::scan::ScanResult;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{self, Write};

/// The component of functions that are only known from a model.
const LIBRARIES: &str = "libraries";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum NodeKind {
    /// A source file, or the libraries.
    Component,
    Function,
    /// What an assumption or guarantee is about.
    Object,
    Assumption,
    Guarantee,
    Finding,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind {
    /// Component to function, function to object.
    Contains,
    /// Function to assumption.
    Assumes,
    /// Function to guarantee.
    Provides,
    /// Assumption or guarantee to object.
    About,
    /// Guarantee to an assumption that holds.
    Satisfies,
    /// Guarantee to an assumption it does not suffice for, or that is open.
    Informs,
    /// Finding to assumption: the potential violation.
    Violates,
    /// Finding to the function that breaks the assumption.
    Blames,
    /// Function to function, and component to component: relies on what the
    /// other guarantees.
    DependsOn,
    /// Function to function: consecutive steps on the path of a finding.
    FlowsTo,
}

#[derive(Debug, Clone, Serialize)]
pub struct Node {
    pub id: String,
    pub kind: NodeKind,
    pub label: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub family: Option<Family>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub status: Option<Status>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confidence: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub loc: Option<Loc>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Edge {
    pub from: String,
    pub to: String,
    pub kind: EdgeKind,
}

#[derive(Debug, Serialize)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
}

fn function(id: &str) -> String {
    format!("function:{id}")
}

fn component(name: &str) -> String {
    format!("component:{name}")
}

pub(crate) fn relative<'a>(file: &'a str, root: &str) -> &'a str {
    let root = root.trim_end_matches('/');
    let inside = file.strip_prefix(root).and_then(|f| f.strip_prefix('/'));
    inside.unwrap_or(file)
}

/// The function a subject belongs to, if one does, and its text.
fn describe(s: &Subject) -> (Option<&str>, String) {
    match s {
        Subject::Return { func } => (Some(func), "result".into()),
        Subject::Param { func, name, .. } => (Some(func), format!("parameter {name}")),
        Subject::Object { func, path } => (Some(func), path.clone()),
        Subject::Shared { path } => (None, path.clone()),
        Subject::Context { func } => (Some(func), "context it runs in".into()),
    }
}

/// The file of each function that has a location in the result. Code from a
/// macro counts for the function that uses it, so the most frequent file wins.
fn files(result: &ScanResult) -> BTreeMap<&str, &str> {
    let mut seen: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut note = |func, file| *seen.entry(func).or_default().entry(file).or_default() += 1;
    for a in &result.assumptions {
        note(a.holder.as_str(), a.loc.file.as_str());
    }
    let evidence = (result.assumptions.iter().flat_map(|a| &a.evidence))
        .chain(result.guarantees.iter().flat_map(|g| &g.evidence))
        .chain(result.findings.iter().flat_map(|f| &f.path));
    for e in evidence {
        note(e.func.as_str(), e.loc.file.as_str());
    }
    seen.into_iter()
        .filter_map(|(func, files)| Some((func, files.into_iter().max_by_key(|(_, n)| *n)?.0)))
        .collect()
}

#[derive(Default)]
struct Builder {
    nodes: BTreeMap<String, Node>,
    edges: BTreeSet<Edge>,
}

impl Builder {
    fn node(&mut self, id: String, kind: NodeKind, label: impl Into<String>) -> &mut Node {
        self.nodes.entry(id.clone()).or_insert_with(|| Node {
            id,
            kind,
            label: label.into(),
            family: None,
            status: None,
            confidence: None,
            loc: None,
        })
    }

    fn edge(&mut self, from: &str, kind: EdgeKind, to: &str) {
        let (from, to) = (from.into(), to.into());
        self.edges.insert(Edge { from, to, kind });
    }

    fn function(&mut self, id: &str) -> String {
        let node = function(id);
        self.node(node.clone(), NodeKind::Function, id);
        node
    }

    /// What a subject names, and the function it belongs to.
    fn object(&mut self, s: &Subject) -> String {
        let (owner, text) = describe(s);
        let id = format!("object:{}:{text}", owner.unwrap_or_default());
        self.node(id.clone(), NodeKind::Object, text);
        if let Some(owner) = owner {
            let owner = self.function(owner);
            self.edge(&owner, EdgeKind::Contains, &id);
        }
        id
    }
}

impl Graph {
    pub fn new(result: &ScanResult) -> Graph {
        let mut b = Builder::default();
        let mut provider = HashMap::new();
        let mut library = BTreeSet::new();
        for g in &result.guarantees {
            provider.insert(&g.id, &g.provider);
            if g.evidence.is_empty() {
                library.insert(g.provider.as_str());
            }
            let n = b.node(g.id.clone(), NodeKind::Guarantee, g.statement.as_str());
            (n.family, n.confidence) = (Some(g.family), Some(g.confidence));
            n.loc = g.evidence.first().map(|e| e.loc.clone());
            let by = b.function(&g.provider);
            b.edge(&by, EdgeKind::Provides, &g.id);
            let object = b.object(&g.subject);
            b.edge(&g.id, EdgeKind::About, &object);
        }
        for a in &result.assumptions {
            let n = b.node(a.id.clone(), NodeKind::Assumption, a.statement.as_str());
            (n.family, n.confidence) = (Some(a.family), Some(a.confidence));
            (n.status, n.loc) = (Some(a.status), Some(a.loc.clone()));
            let holder = b.function(&a.holder);
            b.edge(&holder, EdgeKind::Assumes, &a.id);
            let object = b.object(&a.subject);
            b.edge(&a.id, EdgeKind::About, &object);
            let kind = match a.status {
                Status::Satisfied => EdgeKind::Satisfies,
                _ => EdgeKind::Informs,
            };
            for g in &a.guarantees {
                let Some(by) = provider.get(g) else { continue };
                b.edge(g, kind, &a.id);
                if **by != a.holder {
                    b.edge(&holder, EdgeKind::DependsOn, &function(by));
                }
            }
        }
        for f in &result.findings {
            let n = b.node(f.id.clone(), NodeKind::Finding, f.title.as_str());
            (n.family, n.confidence) = (Some(f.family), Some(f.confidence));
            n.loc = f.path.last().map(|e| e.loc.clone());
            b.edge(&f.id, EdgeKind::Violates, &f.assumption);
            let violator = b.function(&f.violator);
            b.edge(&f.id, EdgeKind::Blames, &violator);
            for g in f.guarantees.iter().filter(|g| provider.contains_key(g)) {
                b.edge(g, EdgeKind::Informs, &f.assumption);
            }
            for step in &f.path {
                b.function(&step.func);
            }
            for pair in f.path.windows(2).filter(|p| p[0].func != p[1].func) {
                let (from, to) = (function(&pair[0].func), function(&pair[1].func));
                b.edge(&from, EdgeKind::FlowsTo, &to);
            }
        }
        b.components(result, &library);
        Graph {
            nodes: b.nodes.into_values().collect(),
            edges: b.edges.into_iter().collect(),
        }
    }

    /// The part within `depth` steps of the nodes `name` stands for: an id, or
    /// the name of a function or file. Components are shown but not passed
    /// through, or everything in a file would be near everything else in it.
    pub fn around(mut self, name: &str, depth: usize) -> Option<Graph> {
        let named = |n: &&Node| {
            let last = |sep| n.label.rsplit(sep).next() == Some(name);
            n.id == name
                || match n.kind {
                    NodeKind::Function => n.label == name || last("::"),
                    NodeKind::Component => n.label == name || last("/"),
                    _ => false,
                }
        };
        let start = self.nodes.iter().filter(named).map(|n| n.id.clone());
        let mut kept: BTreeSet<String> = start.collect();
        if kept.is_empty() {
            return None;
        }
        let mut next: HashMap<&str, Vec<&str>> = HashMap::new();
        for e in &self.edges {
            next.entry(&e.from).or_default().push(&e.to);
            next.entry(&e.to).or_default().push(&e.from);
        }
        let mut frontier: Vec<String> = kept.iter().cloned().collect();
        for step in 0..depth {
            let mut found = vec![];
            for id in &frontier {
                if step > 0 && id.starts_with("component:") {
                    continue;
                }
                for n in next.get(id.as_str()).into_iter().flatten() {
                    if kept.insert(n.to_string()) {
                        found.push(n.to_string());
                    }
                }
            }
            frontier = found;
        }
        self.nodes.retain(|n| kept.contains(&n.id));
        self.edges
            .retain(|e| kept.contains(&e.from) && kept.contains(&e.to));
        Some(self)
    }

    /// Graphviz text.
    pub fn dot(&self, out: &mut dyn Write) -> io::Result<()> {
        writeln!(out, "digraph fracture {{")?;
        writeln!(out, "  rankdir=LR;\n  node [fontname=\"Helvetica\"];")?;
        for n in &self.nodes {
            let shape = match n.kind {
                NodeKind::Component => "folder",
                NodeKind::Function => "box",
                NodeKind::Object => "ellipse",
                NodeKind::Assumption => "note",
                NodeKind::Guarantee => "component",
                NodeKind::Finding => "octagon",
            };
            let color = match (n.kind, n.status) {
                (NodeKind::Finding, _) | (_, Some(Status::Mismatched)) => ", color=red",
                (_, Some(Status::Satisfied)) => ", color=darkgreen",
                _ => "",
            };
            let (id, label) = (quote(&n.id), quote(&n.label));
            writeln!(out, "  {id} [label={label}, shape={shape}{color}];")?;
        }
        for e in &self.edges {
            let kind = serde_json::to_value(e.kind)?;
            let kind = kind.as_str().unwrap_or_default().replace('_', " ");
            let (from, to) = (quote(&e.from), quote(&e.to));
            writeln!(out, "  {from} -> {to} [label=\"{kind}\"];")?;
        }
        writeln!(out, "}}")
    }
}

impl Builder {
    /// Puts functions into components, and lifts dependencies to them.
    fn components(&mut self, result: &ScanResult, library: &BTreeSet<&str>) {
        let mut of = BTreeMap::new();
        for (func, file) in files(result) {
            of.insert(function(func), relative(file, &result.root).to_string());
        }
        for func in library {
            of.entry(function(func)).or_insert(LIBRARIES.into());
        }
        for (func, name) in &of {
            if self.nodes.contains_key(func) {
                self.node(component(name), NodeKind::Component, name.as_str());
                self.edge(&component(name), EdgeKind::Contains, func);
            }
        }
        let depends = self.edges.iter().filter(|e| e.kind == EdgeKind::DependsOn);
        let lifted: Vec<_> = depends
            .filter_map(|e| Some((of.get(&e.from)?, of.get(&e.to)?)))
            .filter(|(a, b)| a != b)
            .map(|(a, b)| (component(a), component(b)))
            .collect();
        for (a, b) in lifted {
            self.edge(&a, EdgeKind::DependsOn, &b);
        }
    }
}

fn quote(s: &str) -> String {
    let s = s.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{}\"", s.replace('\n', " "))
}

/// Follows an assumption, or that of a finding, to what is guaranteed about it
/// and to the findings it leads to. `None` if there is no such id.
pub fn trace(result: &ScanResult, id: &str, out: &mut dyn Write) -> Option<io::Result<()>> {
    let finding = result.findings.iter().find(|f| f.id == id);
    let a = result.assumption(finding.map_or(id, |f| &f.assumption))?;
    let only = |f: &&Finding| f.assumption == a.id && finding.is_none_or(|x| x.id == f.id);
    let findings: Vec<&Finding> = result.findings.iter().filter(only).collect();
    // A finding names the guarantees that matter to it.
    let guarantees = match finding {
        Some(f) if !f.guarantees.is_empty() => f.guarantees.clone(),
        _ => {
            let extra = findings.iter().flat_map(|f| &f.guarantees);
            a.guarantees.iter().chain(extra).cloned().collect()
        }
    };
    Some(write_trace(result, a, &findings, &guarantees, out))
}

fn write_trace(
    result: &ScanResult,
    a: &Assumption,
    findings: &[&Finding],
    guarantees: &[String],
    out: &mut dyn Write,
) -> io::Result<()> {
    let steps = |out: &mut dyn Write, steps: &[Evidence]| {
        for e in steps {
            let file = relative(&e.loc.file, &result.root);
            writeln!(out, "    {file}:{}  {}: {}", e.loc.line, e.func, e.note)?;
        }
        Ok::<(), io::Error>(())
    };
    let status = match a.status {
        Status::Satisfied => "satisfied",
        Status::Mismatched => "mismatched",
        Status::Unknown => "unknown",
    };
    writeln!(out, "Assumption {} ({}, {status})", a.id, a.family)?;
    writeln!(out, "  {}", a.statement)?;
    let file = relative(&a.loc.file, &result.root);
    writeln!(out, "  held by {} at {file}:{}", a.holder, a.loc.line)?;
    steps(out, &a.evidence)?;
    let mut seen = BTreeSet::new();
    let ids = guarantees.iter().filter(|g| seen.insert(*g));
    let guarantees: Vec<&Guarantee> = ids.filter_map(|g| result.guarantee(g)).collect();
    if guarantees.is_empty() {
        writeln!(out, "\nNo guarantee about it is known.")?;
    }
    for g in guarantees {
        writeln!(out, "\nGuarantee {}", g.id)?;
        writeln!(out, "  {}", g.statement)?;
        match g.evidence.is_empty() {
            true => writeln!(out, "  given by {}, as a model describes it", g.provider)?,
            false => writeln!(out, "  given by {}", g.provider)?,
        }
        steps(out, &g.evidence)?;
    }
    for f in findings {
        writeln!(out, "\nFinding {} ({:.2})", f.id, f.confidence)?;
        writeln!(out, "  {}", f.title)?;
        steps(out, &f.path)?;
    }
    Ok(())
}
