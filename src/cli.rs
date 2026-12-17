//! The command line.

use crate::capture;
use crate::contract::{Classification, Family, Status};
use crate::frontend::{self, Inputs};
use crate::program::Models;
use crate::scan::{self, ScanResult};
use clap::{Parser, Subcommand};
use std::ffi::OsString;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Parser)]
#[command(version, about)]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Discover assumptions and report the ones nothing guarantees.
    #[command(alias = "analyze")]
    Scan(ScanArgs),
    /// Run a build and record how it compiles each C file, for `scan`.
    Capture(CaptureArgs),
}

#[derive(clap::Args)]
struct CaptureArgs {
    /// Where to write compile_commands.json.
    #[arg(long, value_name = "DIR", default_value = ".fracture")]
    out: PathBuf,
    /// The build command, such as `make -j2`. Its exit code is passed on.
    #[arg(last = true, required = true, value_name = "BUILD")]
    build: Vec<OsString>,
}

#[derive(clap::Args)]
struct ScanArgs {
    /// A project directory, C files, or .fir.json files.
    #[arg(required = true)]
    paths: Vec<PathBuf>,
    /// Print the full result as JSON.
    #[arg(long)]
    json: bool,
    /// Extra model file describing library or project functions.
    #[arg(long, value_name = "FILE")]
    model: Vec<PathBuf>,
    /// Only run this family. Can be repeated.
    #[arg(long, value_name = "NAME")]
    family: Vec<Family>,
    /// Compiler flags for C files given directly.
    #[arg(last = true, value_name = "CLANG_FLAGS")]
    flags: Vec<String>,
}

/// Parses the command line and runs it. Exit code 2 means the scan itself
/// failed; findings do not change the exit code.
pub fn main() -> ExitCode {
    if let Some(code) = capture::shim() {
        return code;
    }
    let result = match Cli::parse().command {
        Cmd::Scan(args) => run_scan(args).map(|()| ExitCode::SUCCESS),
        Cmd::Capture(args) => capture::run(&args.out, &args.build),
    };
    match result {
        Ok(code) => code,
        Err(e) => {
            eprintln!("fracture: {e}");
            ExitCode::from(2)
        }
    }
}

fn run_scan(args: ScanArgs) -> Result<(), String> {
    let mut models = Models::shipped();
    for path in &args.model {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        models
            .overlay(&text)
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    let inputs = Inputs::find(&args.paths, args.flags)?;
    for (dir, _) in &inputs.databases {
        let db = dir.join(capture::DATABASE);
        eprintln!("fracture: using {}", db.display());
    }
    let loaded = frontend::load(&inputs, Path::new(".fracture/fir"), models)?;
    let mut result = scan::analyze(&loaded.program, &args.family);
    result.failed = loaded.failed;
    let saved = result.save(Path::new("."))?;

    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let written = if args.json {
        serde_json::to_writer_pretty(&mut out, &result)
            .map_err(std::io::Error::from)
            .and_then(|()| writeln!(out))
    } else {
        list(&mut out, &result, &saved)
    };
    match written.and_then(|()| out.flush()) {
        // The reader closed the pipe early, e.g. `| head`.
        Err(e) if e.kind() == ErrorKind::BrokenPipe => Ok(()),
        r => r.map_err(|e| format!("cannot write output: {e}")),
    }
}

/// A plain listing of findings, best first.
fn list(out: &mut impl Write, r: &ScanResult, saved: &Path) -> std::io::Result<()> {
    for f in &r.findings {
        let class = match f.classification {
            Classification::PotentialIssue => "potential issue",
            Classification::StrongCandidate => "strong candidate",
            Classification::VerifiedVulnerability => "verified vulnerability",
        };
        writeln!(
            out,
            "{} [{}] {:.2} {class}: {}",
            f.id, f.family, f.confidence, f.title
        )?;
        if let Some(a) = r.assumption(&f.assumption) {
            writeln!(
                out,
                "  assumes:    {} ({}:{})",
                a.statement, a.loc.file, a.loc.line
            )?;
        }
        for g in f.guarantees.iter().filter_map(|g| r.guarantee(g)) {
            writeln!(out, "  guaranteed: {}", g.statement)?;
        }
        writeln!(out, "  why:        {}", f.why)?;
        for e in &f.path {
            writeln!(
                out,
                "    {}:{} in {}: {}",
                e.loc.file, e.loc.line, e.func, e.note
            )?;
        }
        writeln!(out)?;
    }
    let partial = r.units.iter().filter(|u| !u.diagnostics.is_empty());
    for u in partial {
        let more = match u.diagnostics.len() {
            1 => String::new(),
            n => format!(" (and {} more errors)", n - 1),
        };
        writeln!(out, "partial: {}: {}{more}", u.file, u.diagnostics[0])?;
    }
    for f in &r.failed {
        writeln!(out, "not analysed: {}: {}", f.file, f.reason)?;
    }
    let count = |s| r.assumptions.iter().filter(|a| a.status == s).count();
    writeln!(
        out,
        "{} findings; {} functions in {} files; {} assumptions ({} satisfied, {} mismatched, {} unknown). Saved to {}",
        r.findings.len(),
        r.functions,
        r.units.len(),
        r.assumptions.len(),
        count(Status::Satisfied),
        count(Status::Mismatched),
        count(Status::Unknown),
        saved.display(),
    )
}
