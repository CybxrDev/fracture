//! Running the families over a program, and the saved result.

use crate::contract::*;
use crate::families::{self, Store};
use crate::program::Program;
use crate::verify;
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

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

/// The reason of a C++ file that was found but not asked for by name.
pub const NOT_C: &str = "Fracture reads only C";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnitReport {
    pub file: String,
    /// Ids of its functions. One that several files share, from a header, is
    /// listed with the first.
    #[serde(default)]
    pub functions: Vec<String>,
    /// Compiler errors; the unit's results are partial if there are any.
    pub diagnostics: Vec<String>,
}

/// Stack of a thread that runs families, which recurse over expressions and
/// calls. The default of 2 MB is less than a main thread has.
const STACK: usize = 64 << 20;

/// Runs the given families, or all if `only` is empty.
pub fn analyze(program: &Program, only: &[Family]) -> ScanResult {
    analyze_with(program, only, 1)
}

/// The same with up to `jobs` families at a time. The result does not depend
/// on `jobs`; peak memory does.
pub fn analyze_with(program: &Program, only: &[Family], jobs: usize) -> ScanResult {
    let ran: Vec<Family> = families::all()
        .iter()
        .map(|f| f.family())
        .filter(|f| only.is_empty() || only.contains(f))
        .collect();
    let next = AtomicUsize::new(0);
    let stores: Vec<Mutex<Store>> = ran.iter().map(|_| Mutex::default()).collect();
    let work = || {
        // Made per thread because a family need not be shareable.
        let families = families::all();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(family) = ran.get(i) else { break };
            let family = families.iter().find(|f| f.family() == *family);
            let mut store = Store::default();
            family.expect("listed above").run(program, &mut store);
            *stores[i].lock().expect("no panics hold the lock") = store;
        }
    };
    std::thread::scope(|s| {
        for _ in 0..jobs.clamp(1, ran.len().max(1)) {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn_scoped(s, work).expect("can start a thread");
        }
    });
    let mut store = Store::default();
    for s in stores {
        store.append(s.into_inner().expect("threads are done"));
    }
    let (mut assumptions, mut guarantees, mut findings) = store.finish();
    families::spell_out_temps(program, &mut assumptions, &mut guarantees, &mut findings);
    verify::mark_code(program, &assumptions, &guarantees, &mut findings);
    ScanResult {
        version: RESULT_VERSION,
        root: program.root.clone(),
        families: ran,
        units: program
            .units
            .iter()
            .zip(program.functions_by_unit())
            .map(|(u, functions)| UnitReport {
                file: u.file.clone(),
                functions,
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
        std::fs::create_dir_all(path.parent().expect("has a parent"))
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
        write_whole(&path, |out| Ok(serde_json::to_writer(out, self)?))?;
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
        serde_json::from_slice(&text).map_err(|e| {
            let path = path.display();
            format!("{path} is damaged: {e}; run `fracture scan` again")
        })
    }
}

/// Writes a file under another name and renames it, so that nobody finds half
/// of it.
pub(crate) fn write_whole(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> std::io::Result<()>,
) -> Result<(), String> {
    let partial = path.with_extension(format!("{}.tmp", std::process::id()));
    let written = File::create(&partial).and_then(|file| {
        let mut out = BufWriter::new(file);
        write(&mut out)?;
        out.flush()?;
        std::fs::rename(&partial, path)
    });
    written.map_err(|e| {
        let _ = std::fs::remove_file(&partial);
        format!("cannot write {}: {e}", path.display())
    })
}
