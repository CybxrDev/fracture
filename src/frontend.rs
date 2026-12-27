//! Finding source files, running the frontend on them, and loading FIR.

use crate::capture::DATABASE;
use crate::ir::{Unit, FIR_VERSION};
use crate::link::{self, normalize, Link};
use crate::program::{flow, Linker, Models, Program, Recipe};
use crate::report::count;
use crate::scan::{FailedFile, NOT_C};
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
    /// C++ files that were found beside them and are not analysed.
    pub not_c: Vec<PathBuf>,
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
                if let Some((dir, files)) = find_database(path)? {
                    let (cpp, c) = files.into_iter().partition(|f| is_cpp(f));
                    inputs.databases.push((dir, c));
                    inputs.not_c.extend::<Vec<_>>(cpp);
                    continue;
                }
                let mut files = vec![];
                walk_dir(path, &mut files)?;
                files.sort();
                let (cpp, files): (Vec<_>, Vec<_>) = files.into_iter().partition(|f| is_cpp(f));
                let (fir, c): (Vec<_>, Vec<_>) = files.into_iter().partition(|f| is_fir(f));
                if c.is_empty() && fir.is_empty() {
                    let but = match cpp.len() {
                        0 => String::new(),
                        n => format!(", only {}", count(n, "C++ file")),
                    };
                    return Err(format!("no C files under {}{but}", path.display()));
                }
                inputs.not_c.extend(cpp);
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

fn is_c(p: &Path) -> bool {
    p.extension().is_some_and(|x| x == "c")
}

fn is_cpp(p: &Path) -> bool {
    let known = ["cc", "cp", "cpp", "cxx", "c++", "C", "CPP"];
    p.extension().is_some_and(|x| known.iter().any(|k| x == *k))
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
            if files.iter().any(|f| is_c(f)) {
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

/// The C and C++ files a database names.
fn database_files(db: &Path) -> Result<Vec<PathBuf>, String> {
    let entries: Vec<DbEntry> = read_json(db)?;
    let mut seen = BTreeSet::new();
    Ok(entries
        .into_iter()
        .map(|e| normalize(&e.directory.join(e.file)))
        .filter(|f| (is_c(f) || is_cpp(f)) && seen.insert(f.clone()))
        .collect())
}

fn walk_dir(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        let hidden = entry.file_name().to_string_lossy().starts_with('.');
        match entry.file_type() {
            Ok(t) if t.is_dir() && !hidden => walk_dir(&path, out)?,
            Ok(t) if t.is_file() && (is_c(&path) || is_cpp(&path) || is_fir(&path)) => {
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
    // Each with the source it was made from, if this scan made it.
    let mut files: Vec<(PathBuf, Option<PathBuf>)> =
        inputs.fir.iter().map(|f| (f.clone(), None)).collect();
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
    let mut linker = Linker::default();
    for (dir, _) in &inputs.databases {
        linker.link(recipes(dir)?);
    }
    let mut linked = 0;
    for (fir, source) in &files {
        match read_unit(fir) {
            Ok(unit) => {
                linker.add(unit);
                linked += 1;
            }
            Err(reason) => {
                if source.is_some() {
                    // Else it would be reused as it is.
                    let _ = std::fs::remove_file(fir);
                }
                failed.push(FailedFile {
                    file: source.as_ref().unwrap_or(fir).display().to_string(),
                    reason,
                });
            }
        }
    }
    if linked == 0 {
        let failed: Vec<String> = failed
            .iter()
            .map(|f| format!("{}: {}", f.file, f.reason))
            .collect();
        return Err(format!(
            "no file could be analysed\n  {}",
            failed.join("\n  ")
        ));
    }
    failed.extend(inputs.not_c.iter().map(|f| FailedFile {
        file: f.display().to_string(),
        reason: NOT_C.into(),
    }));
    Ok(Loaded {
        program: linker.finish(models),
        failed,
    })
}

/// Removes what earlier scans left in `dir`, except the FIR in `files` and the
/// lists of what it was made from.
fn prune(dir: &Path, files: &[(PathBuf, Option<PathBuf>)]) -> Result<(), String> {
    let keep: HashSet<&OsStr> = files.iter().filter_map(|(f, _)| f.file_name()).collect();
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

/// Reads FIR and checks what the engine relies on. The error is without the
/// file name.
fn read_unit(path: &Path) -> Result<Unit, String> {
    let text = std::fs::read(path).map_err(|e| format!("cannot read its FIR: {e}"))?;
    let unit: Unit =
        serde_json::from_slice(&text).map_err(|e| format!("cannot read its FIR: {e}"))?;
    if unit.fir_version != FIR_VERSION {
        return Err(format!(
            "its FIR has version {}, but this engine reads version {FIR_VERSION}",
            unit.fir_version
        ));
    }
    check_blocks(&unit)?;
    Ok(unit)
}

/// Whether every block that a function names is there.
fn check_blocks(unit: &Unit) -> Result<(), String> {
    for f in &unit.functions {
        let missing = |b: &u32| *b as usize >= f.blocks.len();
        if missing(&f.entry) {
            return Err(format!("bad FIR: `{}` has no block {}", f.id, f.entry));
        }
        for (b, i) in f.blocks.iter().zip(0..) {
            if b.id != i {
                let (f, id) = (&f.id, b.id);
                return Err(format!("bad FIR: block {i} of `{f}` has the id {id}"));
            }
            if let Some(to) = flow::successors(&b.term.kind).into_iter().find(missing) {
                return Err(format!("bad FIR: `{}` has no block {to}", f.id));
            }
        }
    }
    Ok(())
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
    files: &mut Vec<(PathBuf, Option<PathBuf>)>,
    failed: &mut Vec<FailedFile>,
) -> Result<(), String> {
    // (Source, FIR) pairs.
    type Done = Vec<(PathBuf, PathBuf)>;
    // Returns what was made and why there might be fewer than asked for.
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
            .filter(|l| !l.is_empty() && !l.contains("ignoring flag:"))
            // Clang counts the errors before they are printed.
            .filter(|l| !l.ends_with(" generated."))
            .map(|l| l.strip_prefix("fracture-clang: ").unwrap_or(l));
        let reason = match (output.status.code(), lines.next()) {
            // Otherwise the error output of a crash is a stack trace.
            (None, Some(l)) if l.starts_with("LLVM ERROR: ") => {
                format!("the frontend crashed ({}): {l}", output.status)
            }
            (None, _) => format!("the frontend crashed ({})", output.status),
            (_, Some(l)) => l.to_string(),
            (_, None) => format!("the frontend produced nothing ({})", output.status),
        };
        Ok((done, reason))
    };
    let batches: Vec<&[PathBuf]> = sources.chunks(BATCH).collect();
    let next = AtomicUsize::new(0);
    type Outcome = Result<(Done, Vec<FailedFile>), String>;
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
        Ok((done, lost))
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
        let (done, lost) = r?;
        for (source, fir) in done {
            if !files.iter().any(|(f, _)| *f == fir) {
                files.push((fir, Some(source)));
            }
        }
        failed.extend(lost);
    }
    Ok(())
}
