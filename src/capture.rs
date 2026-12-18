//! Recording a build's compile commands.
//!
//! `fracture capture -- make` runs the build with a directory of compiler
//! names (`cc`, `gcc`, ...) first on `PATH`. Each is a symlink to this
//! executable, which notices the name it was called by, writes down the
//! command and then becomes the real compiler. Compilers named by path in
//! `CC` get a shim whose own path contains the real one.
//!
//! The build must not notice: a shim prints nothing of its own, and the real
//! compiler sees the original `PATH`. Shims stay behind after the build,
//! because `configure` may have written their paths into a Makefile. Without a
//! capture running they only pass the call on.
//!
//! Archivers and linkers get shims too, so that a scan knows which objects
//! form one program. Those commands go into a second file next to the first.

use crate::link::{self, Link};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::io::ErrorKind;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

pub const DATABASE: &str = "compile_commands.json";

/// Holds `bin` (shims by name), `abs` (shims by path) and, only while a build
/// is being captured, `records`.
const SHIMS: &str = "fracture-shims";
/// Programs that take a whole compiler command as their arguments.
const WRAPPERS: [&str; 3] = ["ccache", "sccache", "distcc"];
/// Variables that name a C compiler, linker or archiver.
const TOOL_VARS: [&str; 6] = ["CC", "HOSTCC", "BUILD_CC", "CC_FOR_BUILD", "LD", "AR"];

/// What one shimmed command did.
#[derive(Debug, Default, Serialize, Deserialize)]
struct Recorded {
    compiles: Vec<Entry>,
    links: Vec<Link>,
}

/// One entry of a compile database.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
struct Entry {
    directory: String,
    file: String,
    arguments: Vec<String>,
}

// --- Running a build ---

/// Runs `build` and writes `out/compile_commands.json`. Returns the build's
/// own exit code.
pub fn run(out: &Path, build: &[OsString]) -> Result<ExitCode, String> {
    let failed = |p: &Path, e: std::io::Error| format!("cannot write {}: {e}", p.display());
    std::fs::create_dir_all(out).map_err(|e| failed(out, e))?;
    let out = out.canonicalize().map_err(|e| failed(out, e))?;
    let shims = Shims::install(&out.join(SHIMS))?;

    let path = std::env::var_os("PATH").unwrap_or_default();
    let mut words = build.iter().map(|w| shims.assignment(w));
    let mut command = Command::new(words.next().ok_or("no build command given")?);
    command.args(words);
    for var in TOOL_VARS {
        if let Some(value) = std::env::var_os(var) {
            command.env(var, shims.compiler(&value));
        }
    }
    let first = std::iter::once(shims.bin.clone());
    let path = std::env::join_paths(first.chain(std::env::split_paths(&path)))
        .map_err(|e| format!("cannot put {} on PATH: {e}", shims.bin.display()))?;
    command.env("PATH", path);

    std::fs::create_dir(&shims.records).map_err(|e| failed(&shims.records, e))?;
    let status = command.status();
    let recorded = read_records(&shims.records);
    let _ = std::fs::remove_dir_all(&shims.records);
    let status =
        status.map_err(|e| format!("cannot run {}: {e}", Path::new(&build[0]).display()))?;
    report(&out, recorded?)?;
    let code = status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
    Ok(ExitCode::from(code as u8))
}

struct Shims {
    exe: PathBuf,
    bin: PathBuf,
    abs: PathBuf,
    records: PathBuf,
}

impl Shims {
    /// Creates a shim for every C compiler, linker and archiver on `PATH`, and
    /// only for those: a `configure` script must not find tools that do not
    /// exist.
    fn install(root: &Path) -> Result<Shims, String> {
        let shims = Shims {
            exe: std::env::current_exe()
                .and_then(|e| e.canonicalize())
                .map_err(|e| format!("cannot find the fracture executable: {e}"))?,
            bin: root.join("bin"),
            abs: root.join("abs"),
            records: root.join("records"),
        };
        for old in [&shims.bin, &shims.records] {
            match std::fs::remove_dir_all(old) {
                Err(e) if e.kind() != ErrorKind::NotFound => {
                    return Err(format!("cannot clear {}: {e}", old.display()))
                }
                _ => {}
            }
        }
        std::fs::create_dir_all(&shims.bin)
            .map_err(|e| format!("cannot create {}: {e}", shims.bin.display()))?;

        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut names = BTreeSet::new();
        for dir in std::env::split_paths(&path) {
            for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let name = entry.file_name();
                if name.to_str().is_some_and(is_tool) && is_executable(&entry.path()) {
                    names.insert(name);
                }
            }
        }
        for name in names {
            shims.link(&shims.bin.join(name))?;
        }
        Ok(shims)
    }

    fn link(&self, shim: &Path) -> Result<(), String> {
        let io = |e: std::io::Error| format!("cannot create {}: {e}", shim.display());
        match std::fs::remove_file(shim) {
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(io(e)),
            _ => {}
        }
        std::fs::create_dir_all(shim.parent().expect("inside the shim directory")).map_err(io)?;
        std::os::unix::fs::symlink(&self.exe, shim).map_err(io)
    }

    /// `word`, or if it is like `CC=/opt/bin/gcc`, the same naming a shim.
    fn assignment(&self, word: &OsStr) -> OsString {
        for var in TOOL_VARS {
            let value = word
                .as_bytes()
                .strip_prefix(var.as_bytes())
                .and_then(|w| w.strip_prefix(b"="));
            if let Some(value) = value {
                let mut out = OsString::from(format!("{var}="));
                out.push(self.compiler(OsStr::from_bytes(value)));
                return out;
            }
        }
        word.to_os_string()
    }

    /// The value of a variable like `CC`, with its first word replaced by a
    /// shim where `PATH` alone would not lead there. A value that cannot be
    /// shimmed is left as it is, with a warning.
    fn compiler(&self, value: &OsStr) -> OsString {
        let bytes = value.as_bytes();
        let start = bytes.len() - bytes.trim_ascii_start().len();
        let len = bytes[start..]
            .iter()
            .position(u8::is_ascii_whitespace)
            .unwrap_or(bytes.len() - start);
        let word = Path::new(OsStr::from_bytes(&bytes[start..start + len]));
        let same = || value.to_os_string();
        let warn = |why: &str| {
            eprintln!(
                "fracture: compiles by {} will not be captured: {why}",
                word.display()
            );
            same()
        };
        if !word.as_os_str().as_bytes().contains(&b'/') {
            // A bare name is found through PATH, but it may be an unusual one.
            let shim = self.bin.join(word);
            if len > 0 && !shim.is_symlink() && find_on_path(word.as_os_str(), &[]).is_some() {
                if let Err(e) = self.link(&shim) {
                    return warn(&e);
                }
            }
            return same();
        }
        let Ok(real) = std::path::absolute(word) else {
            return same();
        };
        if !is_executable(&real) || Shim::parse(&real).is_some() {
            return same();
        }
        let shim = self.abs.join(real.strip_prefix("/").unwrap_or(&real));
        if shim
            .as_os_str()
            .as_bytes()
            .iter()
            .any(u8::is_ascii_whitespace)
        {
            return warn("the path of the output directory contains a space");
        }
        if let Err(e) = self.link(&shim) {
            return warn(&e);
        }
        let mut out = bytes[..start].to_vec();
        out.extend(shim.as_os_str().as_bytes());
        out.extend(&bytes[start + len..]);
        OsString::from_vec(out)
    }
}

/// Whether a program name looks like a C compiler: `cc`, `gcc-13`,
/// `x86_64-linux-gnu-gcc`, or a compiler wrapper.
fn is_compiler(name: &str) -> bool {
    if WRAPPERS.contains(&name) {
        return true;
    }
    let version = |s: &str| {
        s.starts_with(|c: char| c.is_ascii_digit())
            && s.chars().all(|c| c.is_ascii_digit() || c == '.')
    };
    let base = match name.rsplit_once('-') {
        Some((base, v)) if version(v) => base,
        _ => name,
    };
    let base = base.rsplit('-').next().unwrap_or(base);
    ["cc", "gcc", "clang", "c99", "c89", "c11", "c17", "tcc"].contains(&base)
}

fn is_linker(name: &str) -> bool {
    name.rsplit('-').next() == Some("ld")
}

fn is_tool(name: &str) -> bool {
    is_compiler(name) || is_linker(name) || link::is_archiver(name)
}

fn is_executable(p: &Path) -> bool {
    std::fs::metadata(p).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

/// All records in the order the compilers started.
fn read_records(dir: &Path) -> Result<Recorded, String> {
    let io = |e: std::io::Error| format!("cannot read {}: {e}", dir.display());
    let mut files = vec![];
    for entry in std::fs::read_dir(dir).map_err(io)? {
        let path = entry.map_err(io)?.path();
        if path.extension().is_some_and(|e| e == "json") {
            files.push(path);
        }
    }
    files.sort();
    let mut all = Recorded::default();
    for f in files {
        let text = std::fs::read(&f).map_err(io)?;
        let some: Recorded =
            serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        all.compiles.extend(some.compiles);
        all.links.extend(some.links);
    }
    Ok(all)
}

/// Writes the databases and says on stderr what is and is not in them.
fn report(out: &Path, recorded: Recorded) -> Result<(), String> {
    let database = &out.join(DATABASE);
    let source = |e: &Entry| Path::new(&e.directory).join(&e.file);
    let mut seen = BTreeSet::new();
    let (kept, gone): (Vec<Entry>, Vec<Entry>) = recorded
        .compiles
        .into_iter()
        .filter(|e| seen.insert(e.clone()))
        .partition(|e| source(e).is_file());
    let deleted: BTreeSet<PathBuf> = gone
        .iter()
        .map(source)
        // What `configure` compiles to try out the compiler.
        .filter(|f| f.file_name() != Some(OsStr::new("conftest.c")))
        .collect();
    for f in &deleted {
        eprintln!(
            "fracture: not captured: {}: the build deleted it",
            f.display()
        );
    }
    if kept.is_empty() {
        eprintln!(
            "fracture: no C compile was captured, so {} was not written. If the project \
             was already built, clean it first. Compilers that a Makefile names by path \
             are only seen when passed as CC, as in `fracture capture -- make CC=/path/to/cc`.",
            database.display()
        );
        return Ok(());
    }

    let files: BTreeSet<PathBuf> = kept.iter().map(source).collect();
    let before: Vec<Entry> = std::fs::read(database)
        .ok()
        .and_then(|t| serde_json::from_slice(&t).ok())
        .unwrap_or_default();
    let missing: BTreeSet<PathBuf> = before
        .iter()
        .map(source)
        .filter(|f| f.is_file() && !files.contains(f))
        .collect();
    if !missing.is_empty() {
        eprintln!(
            "fracture: the previous database also had {} files that this build did not \
             compile, such as {}. Clean and capture again to cover everything.",
            missing.len(),
            missing.first().expect("not empty").display()
        );
    }

    write_database(&out.join(link::DATABASE), &recorded.links)?;
    write_database(database, &kept)?;
    eprintln!(
        "fracture: captured {} compile commands for {} files and {} link commands in {}",
        kept.len(),
        files.len(),
        recorded.links.len(),
        database.display()
    );
    Ok(())
}

fn write_database(path: &Path, entries: &[impl Serialize]) -> Result<(), String> {
    let io = |e: std::io::Error| format!("cannot write {}: {e}", path.display());
    let mut text = serde_json::to_vec_pretty(entries).expect("plain strings");
    text.push(b'\n');
    let partial = path.with_extension("json.tmp");
    std::fs::write(&partial, text).map_err(io)?;
    std::fs::rename(&partial, path).map_err(io)
}

// --- Being a compiler ---

/// Where a shim is and what it stands for.
struct Shim {
    root: PathBuf,
    /// The real compiler, for shims made for a path.
    real: Option<PathBuf>,
}

impl Shim {
    fn parse(path: &Path) -> Option<Shim> {
        let parts: Vec<Component> = path.components().collect();
        let at = parts.iter().position(|c| c.as_os_str() == SHIMS)?;
        let rest = &parts[at + 1..];
        let real = match rest.first()?.as_os_str().to_str()? {
            "bin" if rest.len() == 2 => None,
            "abs" if rest.len() >= 2 => {
                Some(Path::new("/").join(rest[1..].iter().collect::<PathBuf>()))
            }
            _ => return None,
        };
        Some(Shim {
            root: parts[..=at].iter().collect(),
            real,
        })
    }
}

/// If this process was started as a compiler shim, records the command and
/// becomes the real compiler. Returns only if it was not, or on failure.
pub fn shim() -> Option<ExitCode> {
    let mut args = std::env::args_os();
    let argv0 = args.next()?;
    let args: Vec<OsString> = args.collect();
    let by_path = argv0.as_bytes().contains(&b'/');
    let shim = if by_path {
        Shim::parse(&std::path::absolute(&argv0).ok()?)?
    } else {
        // `make` passes on the bare name it looked up in PATH.
        Shim::parse(&std::env::current_exe().ok()?)
            .or_else(|| Shim::parse(&find_on_path(&argv0, &[])?))?
    };
    let bin = shim.root.join("bin");
    let name = Path::new(&argv0).file_name()?;
    let real = shim
        .real
        .or_else(|| find_on_path(name, std::slice::from_ref(&bin)));
    let Some(real) = real else {
        eprintln!("{}: command not found", Path::new(name).display());
        return Some(ExitCode::from(127));
    };
    let called = if by_path {
        real.clone().into_os_string()
    } else {
        argv0
    };
    record(&shim.root.join("records"), &called, &args);

    let mut command = Command::new(&real);
    command.arg0(&called).args(&args);
    if let Some(path) = std::env::var_os("PATH") {
        let dirs = std::env::split_paths(&path).filter(|d| *d != bin);
        if let Ok(path) = std::env::join_paths(dirs) {
            command.env("PATH", path);
        }
    }
    let e = command.exec();
    eprintln!("{}: {e}", real.display());
    Some(ExitCode::from(if e.kind() == ErrorKind::NotFound {
        127
    } else {
        126
    }))
}

/// Finds a program the way the shell does. With `skip`, directories up to and
/// including the first of those are tried last: a script earlier on `PATH`
/// that passes calls on to the next one must not get them back.
fn find_on_path(name: &OsStr, skip: &[PathBuf]) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    let mut dirs: Vec<PathBuf> = std::env::split_paths(&path).collect();
    if let Some(i) = dirs.iter().position(|d| skip.contains(d)) {
        dirs.rotate_left(i + 1);
    }
    dirs.into_iter()
        .filter(|d| !skip.contains(d))
        // An empty entry means the working directory.
        .map(|d| Path::new(".").join(d).join(name))
        .find(|p| is_executable(p))
}

/// Writes down one compiler call, if a build is being captured. Failures are
/// silent, because anything printed here would look like compiler output.
fn record(dir: &Path, called: &OsStr, args: &[OsString]) {
    if !dir.is_dir() {
        return;
    }
    let Ok(cwd) = std::env::current_dir() else {
        return;
    };
    let text = |s: &OsStr| s.to_string_lossy().into_owned();
    let words = std::iter::once(text(called)).chain(args.iter().map(|a| text(a)));
    let recorded = commands(&text(cwd.as_os_str()), expand(words, &cwd, 0));
    if recorded.compiles.is_empty() && recorded.links.is_empty() {
        return;
    }
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    // The name is unique, and the rename keeps half-written files out.
    let name = dir.join(format!("{now:024}-{}", std::process::id()));
    let partial = name.with_extension("tmp");
    if serde_json::to_vec(&recorded).is_ok_and(|t| std::fs::write(&partial, t).is_ok()) {
        let _ = std::fs::rename(&partial, name.with_extension("json"));
    }
}

/// Replaces `@file` by the arguments in that file, which may be gone by the
/// time the build is over.
fn expand(args: impl IntoIterator<Item = String>, cwd: &Path, depth: u32) -> Vec<String> {
    let mut out = vec![];
    for a in args {
        let inner = match a.strip_prefix('@') {
            Some(file) if depth < 16 => std::fs::read(cwd.join(file)).ok(),
            _ => None,
        };
        match inner {
            Some(text) => {
                let words = split_words(&String::from_utf8_lossy(&text));
                out.extend(expand(words, cwd, depth + 1));
            }
            None => out.push(a),
        }
    }
    out
}

/// Splits a response file as GCC does: at white space, with both kinds of
/// quotes, and a backslash escaping any character.
fn split_words(text: &str) -> Vec<String> {
    let mut out = vec![];
    let mut word: Option<String> = None;
    let mut quote = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => word.get_or_insert_default().extend(chars.next()),
            c if quote == Some(c) => quote = None,
            '"' | '\'' if quote.is_none() => {
                quote = Some(c);
                word.get_or_insert_default();
            }
            c if quote.is_none() && c.is_whitespace() => out.extend(word.take()),
            c => word.get_or_insert_default().push(c),
        }
    }
    out.extend(word);
    out
}

/// Options whose value is the next argument.
const TAKES_VALUE: &[&str] = &[
    "-o",
    "-I",
    "-D",
    "-U",
    "-L",
    "-l",
    "-x",
    "-F",
    "-B",
    "-T",
    "-u",
    "-z",
    "-e",
    "-A",
    "-include",
    "-imacros",
    "-include-pch",
    "-isystem",
    "-iquote",
    "-idirafter",
    "-iprefix",
    "-iwithprefix",
    "-iwithprefixbefore",
    "-isysroot",
    "-iframework",
    "--sysroot",
    "-MF",
    "-MT",
    "-MQ",
    "-MJ",
    "-arch",
    "-target",
    "--param",
    "-aux-info",
    "-wrapper",
    "-dumpbase",
    "-dumpbase-ext",
    "-dumpdir",
    "-working-directory",
    "-mllvm",
    "-Xlinker",
    "-Xassembler",
    "-Xpreprocessor",
    "-Xclang",
    "-Xanalyzer",
    "-framework",
    "-weak_framework",
    "-weak_library",
    "-force_load",
    "-install_name",
    "-compatibility_version",
    "-current_version",
    "-rpath",
    "-undefined",
    "-init",
    "-exported_symbols_list",
    "-unexported_symbols_list",
    "-bundle_loader",
    "-filelist",
];

/// What a command line of a shimmed program compiles and links.
fn commands(directory: &str, words: Vec<String>) -> Recorded {
    let name = words[0].rsplit('/').next().unwrap_or(&words[0]);
    if link::is_archiver(name) || is_linker(name) {
        let made = match is_linker(name) {
            true => link::link(directory, &words, TAKES_VALUE),
            false => link::archive(directory, &words),
        };
        return Recorded {
            compiles: vec![],
            links: made.into_iter().collect(),
        };
    }
    let no_link = ["-c", "-S", "-E", "-M", "-MM", "-fsyntax-only"];
    let made = match words.iter().any(|w| no_link.contains(&w.as_str())) {
        true => None,
        false => link::link(directory, unwrapped(&words), TAKES_VALUE),
    };
    Recorded {
        links: made.into_iter().collect(),
        compiles: entries(directory, words),
    }
}

/// The command without `ccache` or the like before it.
fn unwrapped(words: &[String]) -> &[String] {
    let base = words[0].rsplit('/').next().unwrap_or(&words[0]);
    match words.len() > 1 && WRAPPERS.contains(&base) && !words[1].starts_with('-') {
        true => &words[1..],
        false => words,
    }
}

/// The database entries for one compiler command: one per C source, each a
/// command that compiles only that source.
fn entries(directory: &str, words: Vec<String>) -> Vec<Entry> {
    let words = unwrapped(&words);
    let has = |names: &[&str]| words.iter().any(|w| names.contains(&w.as_str()));
    // Preprocessing only, usually to find dependencies.
    if has(&["-E", "-M", "-MM"]) {
        return vec![];
    }
    let links = !has(&["-c", "-S", "-fsyntax-only"]);

    let mut sources = vec![];
    let mut dropped = vec![];
    let mut i = 1;
    while i < words.len() {
        let w = words[i].as_str();
        let len = if TAKES_VALUE.contains(&w) { 2 } else { 1 };
        if !w.starts_with('-') {
            if w.ends_with(".c") {
                sources.push(i);
            } else if links {
                dropped.push(i);
            }
        } else if links && w.starts_with("-o") {
            dropped.extend(i..i + len);
        }
        i += len;
    }
    sources
        .iter()
        .map(|&source| {
            let mut arguments = vec![words[0].clone()];
            if links {
                arguments.push("-c".to_string());
            }
            for (i, w) in words.iter().enumerate().skip(1) {
                if i == source || !(sources.contains(&i) || dropped.contains(&i)) {
                    arguments.push(w.clone());
                }
            }
            Entry {
                directory: directory.to_string(),
                file: words[source].clone(),
                arguments,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compiles(line: &str) -> Vec<String> {
        entries("/p", split_words(line))
            .iter()
            .map(|e| e.arguments.join(" "))
            .collect()
    }

    #[test]
    fn one_entry_per_source() {
        assert_eq!(
            compiles("cc -DX -c a.c sub/b.c -Iinc"),
            ["cc -DX -c a.c -Iinc", "cc -DX -c sub/b.c -Iinc"]
        );
        assert_eq!(compiles("cc -c -o a.o a.c"), ["cc -c -o a.o a.c"]);
    }

    #[test]
    fn linking_is_left_out() {
        assert_eq!(
            compiles("cc -O2 a.c x.o b.c libz.a -lm -o prog"),
            ["cc -c -O2 a.c -lm", "cc -c -O2 b.c -lm"]
        );
        assert!(compiles("cc a.o b.o -o prog").is_empty());
    }

    #[test]
    fn option_values_are_not_sources() {
        assert_eq!(
            compiles("cc -include pre.c -MT x.c -c a.c"),
            ["cc -include pre.c -MT x.c -c a.c"]
        );
        for line in [
            "cc -MM a.c",
            "cc -E a.c",
            "cc --version",
            "cc -c -",
            "cc -c a.s",
        ] {
            assert!(compiles(line).is_empty(), "{line}");
        }
    }

    #[test]
    fn wrappers_are_removed() {
        assert_eq!(compiles("/x/ccache gcc -c a.c"), ["gcc -c a.c"]);
        assert!(compiles("ccache --show-stats").is_empty());
    }

    #[test]
    fn compiler_names() {
        for n in [
            "cc",
            "gcc-13",
            "clang-19.1",
            "arm-none-eabi-gcc",
            "x86_64-linux-gnu-gcc-12",
            "ccache",
        ] {
            assert!(is_compiler(n), "{n}");
        }
        for n in [
            "gcc-ar",
            "clang-format",
            "clang-format-19",
            "cc1",
            "c++",
            "rcc",
            "clangd",
            "rm",
        ] {
            assert!(!is_compiler(n), "{n}");
        }
        assert!(is_tool("ld") && is_tool("gcc-ar") && !is_tool("ranlib"));
    }

    #[test]
    fn links_are_recorded_apart_from_compiles() {
        let r = commands("/p", split_words("ccache gcc -O2 a.c b.o -o prog"));
        assert_eq!((r.compiles.len(), r.links.len()), (1, 1));
        assert_eq!(r.links[0].inputs, ["a.c", "b.o"]);
        for line in ["cc -c a.c", "cc -E a.c", "cc -v", "ar t l.a"] {
            assert!(commands("/p", split_words(line)).links.is_empty(), "{line}");
        }
        assert_eq!(commands("/p", split_words("ar r l.a a.o")).links.len(), 1);
    }

    #[test]
    fn response_file_quoting() {
        assert_eq!(
            split_words("-DA='x y'\n\"-DB=\\\"q\\\"\" a\\ b.c ''\t-c"),
            ["-DA=x y", "-DB=\"q\"", "a b.c", "", "-c"]
        );
    }

    #[test]
    fn shim_paths() {
        let s = Shim::parse(Path::new("/p/.fracture/fracture-shims/abs/usr/bin/cc")).unwrap();
        assert_eq!(s.real.unwrap(), Path::new("/usr/bin/cc"));
        assert_eq!(s.root, Path::new("/p/.fracture/fracture-shims"));
        let s = Shim::parse(Path::new("/p/fracture-shims/bin/gcc")).unwrap();
        assert!(s.real.is_none());
        assert!(Shim::parse(Path::new("/usr/bin/fracture")).is_none());
    }
}
