//! The command line.

use crate::capture;
use crate::contract::{Classification, Family};
use crate::frontend::{self, Inputs};
use crate::program::Models;
use crate::report::{self, Filter, Format, Report};
use crate::scan::{self, ScanResult};
use clap::{Parser, Subcommand, ValueEnum};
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
    /// Show the findings of the last scan in this directory again.
    Report(ReportArgs),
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
    /// Extra model file describing library or project functions.
    #[arg(long, value_name = "FILE")]
    model: Vec<PathBuf>,
    #[command(flatten)]
    view: ViewArgs,
    /// Compiler flags for C files given directly.
    #[arg(last = true, value_name = "CLANG_FLAGS")]
    flags: Vec<String>,
}

#[derive(clap::Args)]
struct ReportArgs {
    /// Show this finding in full and list every finding with the same cause.
    #[arg(long, value_name = "ID", conflicts_with_all = ["focus", "family", "min_confidence", "limit"])]
    finding: Option<String>,
    #[command(flatten)]
    view: ViewArgs,
}

/// How findings are shown. None of this changes what a scan concludes.
#[derive(clap::Args)]
struct ViewArgs {
    /// Only show findings that involve this function, file or directory. Can
    /// be repeated.
    #[arg(long, value_name = "NAME")]
    focus: Vec<String>,
    /// Only this family. Can be repeated. `scan` skips the others.
    #[arg(long, value_name = "NAME")]
    family: Vec<Family>,
    /// Only show findings with at least this confidence, from 0 to 1.
    #[arg(long, value_name = "N", value_parser = confidence, default_value = "0")]
    min_confidence: f64,
    /// Show at most this many groups of findings; 0 shows all. The default
    /// is 20, and all for JSON.
    #[arg(long, value_name = "N")]
    limit: Option<usize>,
    #[arg(long, value_enum, default_value = "text")]
    format: Format,
    /// The same as `--format json`.
    #[arg(long, conflicts_with = "format")]
    json: bool,
    /// Exit with code 1 if a selected finding is at least this strong,
    /// whether or not `--limit` shows it.
    #[arg(long, value_enum, value_name = "CLASS")]
    fail_on: Option<FailOn>,
}

#[derive(Clone, Copy, ValueEnum)]
enum FailOn {
    Potential,
    Strong,
    Verified,
}

impl From<FailOn> for Classification {
    fn from(c: FailOn) -> Classification {
        match c {
            FailOn::Potential => Classification::PotentialIssue,
            FailOn::Strong => Classification::StrongCandidate,
            FailOn::Verified => Classification::VerifiedVulnerability,
        }
    }
}

fn confidence(s: &str) -> Result<f64, String> {
    let n = s.parse().ok().filter(|n| (0.0..=1.0).contains(n));
    n.ok_or_else(|| "not a number from 0 to 1".into())
}

/// Parses the command line and runs it. Exit codes: 0 when the command
/// worked, 1 when `--fail-on` applies, 2 when the command failed.
pub fn main() -> ExitCode {
    if let Some(code) = capture::shim() {
        return code;
    }
    let result = match Cli::parse().command {
        Cmd::Scan(args) => run_scan(args),
        Cmd::Report(args) => run_report(args),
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

fn run_scan(args: ScanArgs) -> Result<ExitCode, String> {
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
    let mut result = scan::analyze(&loaded.program, &args.view.family);
    result.failed = loaded.failed;
    let saved = result.save(Path::new("."))?;
    eprintln!("fracture: saved to {}", saved.display());
    show(&result, &args.view, None)
}

fn run_report(args: ReportArgs) -> Result<ExitCode, String> {
    let result = ScanResult::load(Path::new("."))?;
    show(&result, &args.view, args.finding.as_deref())
}

/// Prints a saved result and decides the exit code.
fn show(result: &ScanResult, view: &ViewArgs, finding: Option<&str>) -> Result<ExitCode, String> {
    let format = if view.json { Format::Json } else { view.format };
    let limit = match view.limit {
        Some(0) => None,
        None if format != Format::Json => Some(20),
        limit => limit,
    };
    let filter = Filter {
        focus: view.focus.clone(),
        families: view.family.clone(),
        min_confidence: view.min_confidence,
        limit,
    };
    let report = match finding {
        Some(id) => Report::of_finding(result, id)
            .ok_or_else(|| format!("the last scan has no finding `{id}`"))?,
        None => Report::new(result, &filter),
    };
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let written = if format == Format::Json {
        serde_json::to_writer_pretty(&mut out, &report.json())
            .map_err(std::io::Error::from)
            .and_then(|()| writeln!(out))
    } else {
        let scanned = ScanResult::path(Path::new("."))
            .metadata()
            .and_then(|m| m.modified())
            .map_err(|e| format!("cannot read the saved scan: {e}"))?;
        let markdown = format == Format::Markdown;
        report::render(&mut out, &report, markdown, finding.is_some(), scanned)
    };
    match written.and_then(|()| out.flush()) {
        // The reader closed the pipe early, e.g. `| head`.
        Err(e) if e.kind() == ErrorKind::BrokenPipe => {}
        r => r.map_err(|e| format!("cannot write output: {e}"))?,
    }
    let fail = view.fail_on.is_some_and(|c| report.strongest >= Some(c.into()));
    Ok(ExitCode::from(u8::from(fail)))
}
