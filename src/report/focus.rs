//! Narrowing a report to functions, files and directories.

use super::Report;
use crate::contract::Finding;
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

/// Ids of internal functions are `file::name`; both forms match.
fn is_function(id: &str, name: &str) -> bool {
    id == name || id.rsplit_once("::").is_some_and(|(_, n)| n == name)
}
