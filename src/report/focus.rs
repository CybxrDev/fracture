//! Narrowing a report to functions, files and directories.

use super::Report;
use crate::contract::Finding;
use crate::scan::{ScanResult, UnitReport};
use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

pub struct Focus {
    names: Vec<(String, PathBuf)>,
    /// Number of path components all analysed files share.
    root: usize,
}

impl Focus {
    pub fn new(names: &[String], root: &str) -> Focus {
        let cwd = std::env::current_dir().unwrap_or_default();
        let path = |n: &String| {
            let path = cwd.join(n);
            path.canonicalize().unwrap_or(path)
        };
        Focus {
            names: names.iter().map(|n| (n.clone(), path(n))).collect(),
            root: Path::new(root).components().count(),
        }
    }

    /// Whether the finding involves one of the names on either side or on the
    /// path between them. No names match everything.
    pub fn matches(&self, report: &Report, f: &Finding) -> bool {
        if self.names.is_empty() {
            return true;
        }
        let a = report.assumption(f);
        let steps = || f.path.iter();
        let mut funcs = vec![&f.violator];
        funcs.extend(a.map(|a| &a.holder));
        funcs.extend(report.guarantees(f).map(|g| &g.provider));
        funcs.extend(steps().map(|e| &e.func));
        let mut files: Vec<_> = steps().map(|e| &e.loc.file).collect();
        files.extend(a.map(|a| &a.loc.file));
        self.names.iter().any(|(name, path)| {
            funcs.iter().any(|id| is_function(id, name))
                || files.iter().any(|file| self.is_in(file, name, path))
        })
    }

    /// `name` may be relative to the working directory, or any run of path
    /// components that does not end above the analysed files.
    fn is_in(&self, file: &str, name: &str, path: &Path) -> bool {
        let file = Path::new(file);
        if file.starts_with(path) {
            return true;
        }
        let parts: Vec<_> = file.components().collect();
        let wanted: Vec<_> = Path::new(name)
            .components()
            .filter(|c| *c != Component::CurDir)
            .collect();
        !wanted.is_empty()
            && parts
                .windows(wanted.len())
                .enumerate()
                .any(|(i, w)| w == wanted && i + w.len() > self.root)
    }
}

/// The first name that is nothing in the scan. A scan of an older version does
/// not say what it saw: then none is.
pub fn unknown_focus<'n>(result: &ScanResult, names: &'n [String]) -> Option<&'n str> {
    let seen = |u: &UnitReport| !u.functions.is_empty();
    if names.is_empty() || result.functions > 0 && !result.units.iter().any(seen) {
        return None;
    }
    let mut funcs: HashSet<&str> = HashSet::new();
    let mut files: HashSet<&str> = HashSet::new();
    for u in &result.units {
        files.insert(&u.file);
        funcs.extend(u.functions.iter().map(|f| f.as_str()));
    }
    let evidence = (result.assumptions.iter().flat_map(|a| &a.evidence))
        .chain(result.guarantees.iter().flat_map(|g| &g.evidence))
        .chain(result.findings.iter().flat_map(|f| &f.path));
    for e in evidence {
        funcs.insert(&e.func);
        files.insert(&e.loc.file);
    }
    for a in &result.assumptions {
        funcs.insert(&a.holder);
        files.insert(&a.loc.file);
    }
    funcs.extend(result.guarantees.iter().map(|g| g.provider.as_str()));
    funcs.extend(result.findings.iter().map(|f| f.violator.as_str()));
    // Headers of which only a function is known.
    let headers: HashSet<String> = funcs
        .iter()
        .filter_map(|f| f.rsplit_once("::"))
        .map(|(file, _)| file.rsplit_once('#').map_or(file, |(file, _)| file))
        // An absolute one replaces the root.
        .map(|file| Path::new(&result.root).join(file))
        .filter_map(|file| file.to_str().map(String::from))
        .collect();
    files.extend(headers.iter().map(|f| f.as_str()));

    let focus = Focus::new(names, &result.root);
    let known = |(name, path): &&(String, PathBuf)| {
        funcs.iter().any(|id| is_function(id, name))
            || files.iter().any(|file| focus.is_in(file, name, path))
    };
    let unknown = focus.names.iter().position(|n| !known(&n))?;
    Some(&names[unknown])
}

/// Ids of internal functions are `file::name`; both forms match.
fn is_function(id: &str, name: &str) -> bool {
    id == name || id.rsplit_once("::").is_some_and(|(_, n)| n == name)
}
