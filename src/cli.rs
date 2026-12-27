//! The command line.

use crate::assist;
use crate::capture;
use crate::contract::{Classification, Family};
use crate::frontend::{self, Inputs};
use crate::graph::{self, Graph};
use crate::program::Models;
use crate::report::source::Sources;
use crate::report::{self, Filter, Format, Report};
use crate::scan::{self, ScanResult};
use crate::verify;
use clap::{Parser, Subcommand, ValueEnum};
use std::ffi::OsString;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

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
    /// Export the assumption graph of the last scan in this directory, or
    /// follow one assumption through it.
    Graph(GraphArgs),
    /// Ask an AI model, through a command of your choice, to explain findings,
    /// suggest contracts and draft tests. This gives source code to that
    /// command. Its answers are never findings.
    Assist(AssistArgs),
    /// Run a build and record how it compiles each C file, for `scan`.
    Capture(CaptureArgs),
    /// Run a reproduction, and mark a finding verified if a sanitizer reports
    /// the same problem in the same place.
    Verify(VerifyArgs),
}

#[derive(clap::Args)]
struct GraphArgs {
    /// Only what is near this function, file, or id of a finding, assumption
    /// or guarantee.
    #[arg(long, value_name = "NAME")]
    around: Option<String>,
    /// How many steps away still counts as near.
    #[arg(long, value_name = "N", default_value = "2", requires = "around")]
    depth: usize,
    #[arg(long, value_enum, default_value = "json")]
    format: GraphFormat,
    /// Print, as text, the chain from this assumption, or the one behind this
    /// finding, to its guarantees and findings.
    #[arg(long, value_name = "ID", conflicts_with_all = ["around", "format"])]
    trace: Option<String>,
}

#[derive(Clone, Copy, ValueEnum)]
enum GraphFormat {
    Json,
    Dot,
}

#[derive(clap::Args)]
struct AssistArgs {
    /// Findings to ask about. Without any, the best of the first groups.
    #[arg(value_name = "ID")]
    findings: Vec<String>,
    /// How many to ask about if none is named.
    #[arg(long, value_name = "N", default_value = "3", value_parser = clap::value_parser!(u8).range(1..=20))]
    top: u8,
    /// What to ask for. Can be repeated; everything by default.
    #[arg(long, value_enum)]
    kind: Vec<assist::Kind>,
    /// Shell command that gets the prompt as input and prints JSON. It runs in
    /// an empty directory.
    #[arg(long, value_name = "CMD", default_value = assist::DEFAULT_COMMAND)]
    command: String,
    /// Print the prompt and run nothing.
    #[arg(long)]
    show_prompt: bool,
    /// Stop the command after this many seconds.
    #[arg(long, value_name = "SECONDS", default_value = "300", value_parser = clap::value_parser!(u64).range(1..=86400))]
    timeout: u64,
    #[arg(long)]
    json: bool,
}

#[derive(clap::Args)]
struct VerifyArgs {
    /// The finding, as `scan` and `report` print it.
    #[arg(value_name = "ID")]
    finding: String,
    /// Run the command again and again, each time with another of the
    /// program's allocations failing. macOS only.
    #[arg(long)]
    fail_alloc: bool,
    /// Run the command with your own rights: it can then change your files,
    /// use the network and stop your programs.
    #[arg(long)]
    no_sandbox: bool,
    /// Stop a run after this many seconds.
    #[arg(long, value_name = "SECONDS", default_value = "60", value_parser = clap::value_parser!(u64).range(1..=86400))]
    timeout: u64,
    /// The command to run, such as `./prog input`. Build the program with -g
    /// and a sanitizer first. In the sandbox it can only write to
    /// .fracture/verify; TMPDIR is in there.
    #[arg(last = true, required = true, value_name = "CMD")]
    command: Vec<String>,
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
    /// Compile this many files and run this many families at the same time.
    /// More is faster and needs more memory; the result is the same.
    #[arg(short, long, value_name = "N", default_value = "2", value_parser = clap::value_parser!(u8).range(1..))]
    jobs: u8,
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
/// worked, 1 when `--fail-on` applies or `verify` did not verify, 2 when the command failed.
pub fn main() -> ExitCode {
    if let Some(code) = capture::shim() {
        return code;
    }
    let result = match Cli::parse().command {
        Cmd::Scan(args) => run_scan(args),
        Cmd::Report(args) => run_report(args),
        Cmd::Graph(args) => run_graph(args),
        Cmd::Assist(args) => run_assist(args),
        Cmd::Capture(args) => capture::run(&args.out, &args.build),
        Cmd::Verify(args) => run_verify(args),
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
    let jobs = args.jobs.into();
    let loaded = frontend::load(&inputs, Path::new(".fracture/fir"), models, jobs)?;
    let mut result = scan::analyze_with(&loaded.program, &args.view.family, jobs);
    result.failed = loaded.failed;
    // A scan can take long: what was verified before must not cost it.
    let applied = verify::apply(&mut result, Path::new("."));
    let saved = result.save(Path::new("."))?;
    eprintln!("fracture: saved to {}", saved.display());
    applied.map_err(damaged)?;
    show(&result, &args.view, None)
}

/// What to do if it cannot be read which findings were verified.
fn damaged(e: String) -> String {
    format!("{e}\n  remove that file, which forgets what was verified, and run `fracture report`")
}

fn run_report(args: ReportArgs) -> Result<ExitCode, String> {
    let mut result = ScanResult::load(Path::new("."))?;
    verify::apply(&mut result, Path::new(".")).map_err(damaged)?;
    show(&result, &args.view, args.finding.as_deref())
}

fn run_graph(args: GraphArgs) -> Result<ExitCode, String> {
    let result = ScanResult::load(Path::new("."))?;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let written = if let Some(id) = &args.trace {
        graph::trace(&result, id, &mut out)
            .ok_or_else(|| format!("the last scan has no assumption or finding `{id}`"))?
    } else {
        let mut graph = Graph::new(&result);
        if let Some(name) = &args.around {
            graph = graph
                .around(name, args.depth)
                .ok_or_else(|| format!("nothing in the graph is called `{name}`"))?;
        }
        match args.format {
            GraphFormat::Dot => graph.dot(&mut out),
            GraphFormat::Json => serde_json::to_writer_pretty(&mut out, &graph)
                .map_err(std::io::Error::from)
                .and_then(|()| writeln!(out)),
        }
    };
    finish_output(written.and_then(|()| out.flush()))?;
    Ok(ExitCode::SUCCESS)
}

fn run_assist(args: AssistArgs) -> Result<ExitCode, String> {
    let dir = Path::new(".");
    let result = ScanResult::load(dir)?;
    let mut asked = vec![];
    for id in &args.findings {
        let f = result.findings.iter().find(|f| f.id == *id);
        asked.push(f.ok_or_else(|| format!("the last scan has no finding `{id}`"))?);
    }
    if asked.is_empty() {
        let everything = Report::new(&result, &Filter::default());
        let best = everything.groups.iter().map(|g| g.members[0]);
        asked = best.take(args.top.into()).collect();
    }
    if asked.is_empty() {
        return Err("the last scan has no findings to ask about".into());
    }
    let kinds = match args.kind.is_empty() {
        true => assist::Kind::value_variants(),
        false => &args.kind[..],
    };
    let mut sources = Sources::new(saved_at(dir)?);
    let prompt = assist::prompt(&result, &asked, kinds, &mut sources)
        .map_err(|e| format!("cannot write the prompt: {e}"))?;
    let mut out = std::io::stdout().lock();
    if args.show_prompt {
        finish_output(out.write_all(prompt.as_bytes()))?;
        return Ok(ExitCode::SUCCESS);
    }
    eprintln!(
        "fracture: giving {} and the code around to `{}`",
        report::count(asked.len(), "finding"),
        args.command
    );
    let answer = assist::ask(&args.command, &prompt, Duration::from_secs(args.timeout))?;
    let suggestions = assist::check(&result, &asked, &args.command, &answer, &mut sources)?;
    let saved = suggestions.save(dir)?;
    eprintln!("fracture: saved to {}", saved.display());
    finish_output(match args.json {
        true => serde_json::to_writer_pretty(&mut out, &suggestions)
            .map_err(std::io::Error::from)
            .and_then(|()| writeln!(out)),
        false => suggestions.render(&asked, &mut out),
    })?;
    Ok(ExitCode::SUCCESS)
}

/// When the scan in `dir` was saved.
fn saved_at(dir: &Path) -> Result<std::time::SystemTime, String> {
    let saved = ScanResult::path(dir).metadata();
    let time = saved.and_then(|m| m.modified());
    time.map_err(|e| format!("cannot read the saved scan: {e}"))
}

/// The reader may close the pipe early, e.g. `| head`.
fn finish_output(written: std::io::Result<()>) -> Result<(), String> {
    match written {
        Err(e) if e.kind() == ErrorKind::BrokenPipe => Ok(()),
        r => r.map_err(|e| format!("cannot write output: {e}")),
    }
}

/// Exit code 1 means that the finding was not verified.
fn run_verify(args: VerifyArgs) -> Result<ExitCode, String> {
    let options = verify::Options {
        fail_alloc: args.fail_alloc,
        sandbox: !args.no_sandbox,
        timeout: Duration::from_secs(args.timeout),
    };
    let verified = verify::verify(&args.finding, &args.command, &options)?;
    Ok(ExitCode::from(u8::from(!verified)))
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
    if let Some(name) = report::unknown_focus(result, &view.focus) {
        return Err(format!(
            "--focus: no function, file or directory of the scan is called `{name}`"
        ));
    }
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
        let scanned = saved_at(Path::new("."))?;
        let markdown = format == Format::Markdown;
        report::render(&mut out, &report, markdown, finding.is_some(), scanned)
    };
    finish_output(written.and_then(|()| out.flush()))?;
    let fail = view
        .fail_on
        .is_some_and(|c| report.strongest >= Some(c.into()));
    Ok(ExitCode::from(u8::from(fail)))
}
