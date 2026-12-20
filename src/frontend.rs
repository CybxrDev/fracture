//! Finding source files, running the frontend on them, and loading FIR.

use crate::capture::DATABASE;
use crate::ir::{Unit, FIR_VERSION};
use crate::link::{self, normalize, Link};
use crate::program::{Linker, Models, Program, Recipe};
use crate::scan::FailedFile;
use serde::Deserialize;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// Files handed to one frontend process.
const BATCH: usize = 16;

/// What to scan, sorted out from the command line.
#[derive(Debug, Default, PartialEq)]
pub struct Inputs {
    /// FIR files, used as they are.
    pub fir: Vec<PathBuf>,
    /// C files, compiled with `flags`.
    pub sources: Vec<PathBuf>,
    /// Directories holding a `compile_commands.json`, with its files.
    pub databases: Vec<(PathBuf, Vec<PathBuf>)>,
    pub flags: Vec<String>,
}

#[derive(Deserialize)]
struct DbEntry {
    directory: PathBuf,
    file: PathBuf,
    #[serde(default)]
    arguments: Vec<String>,
}

impl Inputs {
    /// Sorts paths into FIR files, C files and projects. A directory is a
    /// project if it, its `build` or its `.fracture` directory has a compile
    /// database that names C files; the first such is used. Otherwise all C
    /// (or else FIR) files under it are taken.
    pub fn find(paths: &[PathBuf], flags: Vec<String>) -> Result<Inputs, String> {
        let mut inputs = Inputs {
            flags,
            ..Inputs::default()
        };
        for path in paths {
            let path = &absolute(path)?;
            if is_fir(path) && path.is_file() {
                inputs.fir.push(path.clone());
            } else if path.is_file() {
                inputs.sources.push(path.clone());
            } else if path.is_dir() {
                if let Some(found) = find_database(path)? {
                    inputs.databases.push(found);
                    continue;
                }
                let mut files = vec![];
                walk_dir(path, &mut files)?;
                files.sort();
                let (fir, c): (Vec<_>, Vec<_>) = files.into_iter().partition(|f| is_fir(f));
                if c.is_empty() && fir.is_empty() {
                    return Err(format!("no C files under {}", path.display()));
                }
                if c.is_empty() {
                    inputs.fir.extend(fir);
                } else {
                    inputs.sources.extend(c);
                }
            } else {
                return Err(format!("{} does not exist", path.display()));
            }
        }
        Ok(inputs)
    }
}

fn is_fir(p: &Path) -> bool {
    p.to_str().is_some_and(|s| s.ends_with(".fir.json"))
}

fn absolute(p: &Path) -> Result<PathBuf, String> {
    std::path::absolute(p)
        .map(|p| normalize(&p))
        .map_err(|e| format!("{}: {e}", p.display()))
}

fn find_database(project: &Path) -> Result<Option<(PathBuf, Vec<PathBuf>)>, String> {
    for dir in ["", "build", ".fracture"] {
        let dir = normalize(&project.join(dir));
        let db = dir.join(DATABASE);
        if db.is_file() {
            let files = database_files(&db)?;
            if !files.is_empty() {
                return Ok(Some((dir, files)));
            }
        }
    }
    Ok(None)
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, String> {
    let text = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))
}

/// How the programs of a build are linked, if `dir` has a record of it.
fn recipes(dir: &Path) -> Result<Vec<Recipe>, String> {
    let recorded = dir.join(link::DATABASE);
    if !recorded.is_file() {
        return Ok(vec![]);
    }
    let links: Vec<Link> = read_json(&recorded)?;
    let compiles: Vec<DbEntry> = read_json(&dir.join(DATABASE))?;
    let objects: HashMap<PathBuf, PathBuf> = compiles
        .into_iter()
        .map(|e| {
            let source = normalize(&e.directory.join(&e.file));
            let object = link::object_of(&e.directory, &source, &e.arguments);
            (object, source)
        })
        .collect();
    Ok(link::recipes(&links, &objects))
}

fn database_files(db: &Path) -> Result<Vec<PathBuf>, String> {
    let entries: Vec<DbEntry> = read_json(db)?;
    let mut seen = BTreeSet::new();
    Ok(entries
        .into_iter()
        .map(|e| normalize(&e.directory.join(e.file)))
        .filter(|f| f.extension().is_some_and(|x| x == "c") && seen.insert(f.clone()))
        .collect())
}

fn walk_dir(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        let hidden = entry.file_name().to_string_lossy().starts_with('.');
        match entry.file_type() {
            Ok(t) if t.is_dir() && !hidden => walk_dir(&path, out)?,
            Ok(t)
                if t.is_file() && (path.extension().is_some_and(|e| e == "c") || is_fir(&path)) =>
            {
                out.push(path)
            }
            _ => {}
        }
    }
    Ok(())
}

/// The frontend binary: `$FRACTURE_CLANG`, else `fracture-clang` next to this
/// executable, else `build/frontend/fracture-clang` in the working directory
/// or above this executable (as when run from `target/`).
pub fn locate() -> Result<PathBuf, String> {
    if let Some(p) = std::env::var_os("FRACTURE_CLANG") {
        let p = PathBuf::from(p);
        return if p.is_file() {
            Ok(p)
        } else {
            Err(format!(
                "FRACTURE_CLANG is set to {}, which does not exist",
                p.display()
            ))
        };
    }
    let built = Path::new("build/frontend/fracture-clang");
    let exe = std::env::current_exe().ok();
    let mut candidates = vec![];
    if let Some(dir) = exe.as_deref().and_then(Path::parent) {
        candidates.push(dir.join("fracture-clang"));
        candidates.push(built.to_path_buf());
        candidates.extend(dir.ancestors().map(|a| a.join(built)));
    }
    candidates.into_iter().find(|c| c.is_file()).ok_or_else(|| {
        "the C frontend `fracture-clang` was not found; build it with scripts/build \
         or set FRACTURE_CLANG to its path"
            .to_string()
    })
}

/// A linked program and the source files that produced nothing.
pub struct Loaded {
    pub program: Program,
    pub failed: Vec<FailedFile>,
}

/// Runs the frontend, up to `jobs` processes at a time, and links all units.
/// FIR is kept in `fir_dir`; the frontend makes again only what has changed.
/// Afterwards the directory holds the units of this scan and no others.
pub fn load(
    inputs: &Inputs,
    fir_dir: &Path,
    models: Models,
    jobs: usize,
) -> Result<Loaded, String> {
    let mut files = inputs.fir.clone();
    let mut failed = vec![];
    if !inputs.sources.is_empty() || !inputs.databases.is_empty() {
        let frontend = locate()?;
        std::fs::create_dir_all(fir_dir)
            .map_err(|e| format!("cannot create {}: {e}", fir_dir.display()))?;
        for (dir, sources) in &inputs.databases {
            let args = |c: &mut Command| {
                c.arg("-p").arg(dir);
            };
            run_all(
                &frontend,
                fir_dir,
                sources,
                jobs,
                &args,
                &|_| {},
                &mut files,
                &mut failed,
            )?;
        }
        let flags = |c: &mut Command| {
            c.arg("--").args(&inputs.flags);
        };
        run_all(
            &frontend,
            fir_dir,
            &inputs.sources,
            jobs,
            &|_| {},
            &flags,
            &mut files,
            &mut failed,
        )?;
        prune(fir_dir, &files)?;
    }
    if files.is_empty() {
        let failed: Vec<String> = failed
            .iter()
            .map(|f| format!("{}: {}", f.file, f.reason))
            .collect();
        return Err(format!(
            "no file could be analysed\n  {}",
            failed.join("\n  ")
        ));
    }
    let mut linker = Linker::default();
    for (dir, _) in &inputs.databases {
        linker.link(recipes(dir)?);
    }
    for f in &files {
        linker.add(read_unit(f)?);
    }
    Ok(Loaded {
        program: linker.finish(models),
        failed,
    })
}

/// Removes what earlier scans left in `dir`, except the FIR in `files` and the
/// lists of what it was made from.
fn prune(dir: &Path, files: &[PathBuf]) -> Result<(), String> {
    let keep: HashSet<&OsStr> = files.iter().filter_map(|f| f.file_name()).collect();
    let error = |e| format!("cannot clean {}: {e}", dir.display());
    for entry in std::fs::read_dir(dir).map_err(error)?.flatten() {
        let name = entry.file_name();
        let text = name.to_string_lossy();
        let fir = text.strip_suffix(".inputs").unwrap_or(&text);
        let is_file = entry.file_type().is_ok_and(|t| t.is_file());
        if is_file && !keep.contains(OsStr::new(fir)) {
            std::fs::remove_file(entry.path()).map_err(error)?;
        }
    }
    Ok(())
}

fn read_unit(path: &Path) -> Result<Unit, String> {
    let text = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let unit: Unit =
        serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    if unit.fir_version != FIR_VERSION {
        return Err(format!(
            "{} has FIR version {}, but this engine reads version {FIR_VERSION}",
            path.display(),
            unit.fir_version
        ));
    }
    Ok(unit)
}

type Args<'a> = &'a (dyn Fn(&mut Command) + Sync);

/// Runs the frontend over `sources` in batches. Files missing from a batch's
/// output are tried once more alone, so one crash costs one file.
#[allow(clippy::too_many_arguments)]
fn run_all(
    frontend: &Path,
    out: &Path,
    sources: &[PathBuf],
    jobs: usize,
    before: Args,
    after: Args,
    files: &mut Vec<PathBuf>,
    failed: &mut Vec<FailedFile>,
) -> Result<(), String> {
    type Done = Vec<(PathBuf, PathBuf)>;
    // Returns (source, FIR) pairs and why there might be fewer than asked for.
    let run = |batch: &[PathBuf]| -> Result<(Done, String), String> {
        let mut c = Command::new(frontend);
        c.arg("--reuse").arg("--out").arg(out);
        before(&mut c);
        c.args(batch);
        after(&mut c);
        let output = c
            .stdin(Stdio::null())
            .output()
            .map_err(|e| format!("cannot run {}: {e}", frontend.display()))?;
        let done = String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|l| l.split_once('\t'))
            .map(|(src, fir)| (normalize(Path::new(src)), PathBuf::from(fir)))
            .collect();
        let errors = String::from_utf8_lossy(&output.stderr);
        let mut lines = errors
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.contains("ignoring flag:"));
        // After a crash the error output is a stack trace.
        let reason = match (output.status.code(), lines.next()) {
            (None, _) => format!("the frontend crashed ({})", output.status),
            (_, Some(l)) => l.to_string(),
            (_, None) => format!("the frontend produced nothing ({})", output.status),
        };
        Ok((done, reason))
    };
    let batches: Vec<&[PathBuf]> = sources.chunks(BATCH).collect();
    let next = AtomicUsize::new(0);
    type Outcome = Result<(Vec<PathBuf>, Vec<FailedFile>), String>;
    let results: Mutex<Vec<(usize, Outcome)>> = Mutex::new(vec![]);
    let one_batch = |batch: &[PathBuf]| -> Outcome {
        let (mut done, first_reason) = run(batch)?;
        let mut lost = vec![];
        for src in batch {
            if done.iter().any(|(s, _)| s == src) {
                continue;
            }
            let (retry, reason) = if batch.len() > 1 {
                run(std::slice::from_ref(src))?
            } else {
                (vec![], first_reason.clone())
            };
            if retry.is_empty() {
                lost.push(FailedFile {
                    file: src.display().to_string(),
                    reason,
                });
            }
            done.extend(retry);
        }
        Ok((done.into_iter().map(|(_, fir)| fir).collect(), lost))
    };
    std::thread::scope(|s| {
        for _ in 0..jobs.min(batches.len()) {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(batch) = batches.get(i) else { break };
                let r = one_batch(batch);
                results
                    .lock()
                    .expect("no panics hold the lock")
                    .push((i, r));
            });
        }
    });
    let mut results = results.into_inner().expect("workers are done");
    results.sort_by_key(|(i, _)| *i);
    for (_, r) in results {
        let (fir, lost) = r?;
        for f in fir {
            if !files.contains(&f) {
                files.push(f);
            }
        }
        failed.extend(lost);
    }
    Ok(())
}
