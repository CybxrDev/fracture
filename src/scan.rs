//! Running the families over a program, and the saved result.

use crate::contract::*;
use crate::families::{self, Store};
use crate::program::Program;
use crate::verify;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

pub const RESULT_VERSION: u32 = 1;

/// Everything a scan concluded. Written to `.fracture/scan.json` and printed
/// by `scan --json`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScanResult {
    pub version: u32,
    /// Directory that file names inside function ids are relative to.
    pub root: String,
    /// The families that ran.
    #[serde(default)]
    pub families: Vec<Family>,
    pub units: Vec<UnitReport>,
    /// Source files that could not be analysed at all.
    pub failed: Vec<FailedFile>,
    pub functions: usize,
    pub assumptions: Vec<Assumption>,
    pub guarantees: Vec<Guarantee>,
    /// Best first.
    pub findings: Vec<Finding>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FailedFile {
    pub file: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnitReport {
    pub file: String,
    /// Compiler errors; the unit's results are partial if there are any.
    pub diagnostics: Vec<String>,
}

/// Runs the given families, or all if `only` is empty.
pub fn analyze(program: &Program, only: &[Family]) -> ScanResult {
    let mut store = Store::default();
    let mut ran = vec![];
    for f in families::all() {
        if only.is_empty() || only.contains(&f.family()) {
            f.run(program, &mut store);
            ran.push(f.family());
        }
    }
    let (assumptions, guarantees, mut findings) = store.finish();
    verify::mark_code(program, &assumptions, &guarantees, &mut findings);
    ScanResult {
        version: RESULT_VERSION,
        root: program.root.clone(),
        families: ran,
        units: program
            .units
            .iter()
            .map(|u| UnitReport {
                file: u.file.clone(),
                diagnostics: u.diagnostics.clone(),
            })
            .collect(),
        failed: vec![],
        functions: program.len(),
        assumptions,
        guarantees,
        findings,
    }
}

impl ScanResult {
    pub fn assumption(&self, id: &str) -> Option<&Assumption> {
        self.assumptions.iter().find(|a| a.id == id)
    }

    pub fn guarantee(&self, id: &str) -> Option<&Guarantee> {
        self.guarantees.iter().find(|g| g.id == id)
    }

    /// Where results live under a working directory.
    pub fn path(dir: &Path) -> PathBuf {
        dir.join(".fracture/scan.json")
    }

    pub fn save(&self, dir: &Path) -> Result<PathBuf, String> {
        let path = Self::path(dir);
        let io = |e: std::io::Error| format!("cannot write {}: {e}", path.display());
        std::fs::create_dir_all(path.parent().expect("has a parent")).map_err(io)?;
        let file = std::fs::File::create(&path).map_err(io)?;
        serde_json::to_writer(std::io::BufWriter::new(file), self)
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
        Ok(path)
    }

    pub fn load(dir: &Path) -> Result<ScanResult, String> {
        let path = Self::path(dir);
        let text = std::fs::read(&path).map_err(|e| {
            format!(
                "cannot read {}: {e}; run `fracture scan` first",
                path.display()
            )
        })?;
        serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))
    }
}
