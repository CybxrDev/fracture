//! Runtime support for findings: runs a reproduction, and marks the finding
//! verified if a report of it matches. See `docs/verify.md`.

mod matching;
pub(crate) mod run;
mod sanitizer;

use crate::contract::*;
use crate::program::{expr::short, Program};
use crate::scan::ScanResult;
use matching::Expected;
use run::{Outcome, Runner, Shim};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// Runs with a failing allocation stop after this many.
const MAX_ALLOCATIONS: u32 = 1000;

pub struct Options {
    /// Repeat the command, each time with another allocation failing.
    pub fail_alloc: bool,
    pub sandbox: bool,
    /// For each run.
    pub timeout: Duration,
}

/// Runs `command` in the working directory and says on standard output what
/// came of it. True if the finding is now verified.
pub fn verify(id: &str, command: &[String], options: &Options) -> Result<bool, String> {
    let here = Path::new(".");
    let result = ScanResult::load(here)?;
    let finding = result
        .findings
        .iter()
        .find(|f| f.id == id)
        .ok_or_else(|| format!("the last scan has no finding `{id}`"))?;
    if finding.code.is_empty() {
        return Err("the saved scan is from an older version; scan again".into());
    }
    let expected = Expected::of(&result, finding)?;
    unchanged(&result, finding)?;
    let in_handler = finding.family == Family::SignalContext;
    if in_handler && options.fail_alloc {
        return Err("--fail-alloc does not apply to signal handlers".into());
    }

    println!("{id}: {}", finding.title);
    let runner = Runner::new(options.sandbox, options.timeout)?;
    let mut refused = BTreeSet::new();
    let mut last;
    let mut n = 1;
    loop {
        let shim = match (in_handler, options.fail_alloc) {
            (true, _) => Some(Shim::SignalCalls(short(&finding.violator))),
            (_, true) => Some(Shim::FailAllocation(n)),
            _ => None,
        };
        let Outcome {
            reports,
            ended,
            allocation_failed,
        } = runner.run(command, shim)?;
        // Without a failed allocation this is an ordinary run.
        let suffix = match allocation_failed {
            true => format!(" with allocation {n} failing"),
            false => String::new(),
        };
        for r in &reports {
            match expected.check(r) {
                Ok(matched) => {
                    let verification = Verification {
                        tool: format!("{}{suffix}", r.tool),
                        command: command.to_vec(),
                        report: r.summary.clone(),
                        matched,
                    };
                    Records::load(here)?
                        .add(finding, verification.clone())
                        .save(here)?;
                    println!("verified by {}: {}", verification.tool, verification.report);
                    for m in &verification.matched {
                        println!("  {m}");
                    }
                    println!("  reports: {}", runner.reports().display());
                    return Ok(true);
                }
                Err(why) => {
                    refused.insert(format!("{}{suffix}\n    {why}", r.summary));
                }
            }
        }
        last = ended;
        if !options.fail_alloc || !allocation_failed || n == MAX_ALLOCATIONS {
            break;
        }
        n += 1;
    }

    println!("not verified. The command ended with: {last}");
    if options.fail_alloc {
        println!("  {n} runs, each with another allocation failing");
    }
    for r in &refused {
        println!("  does not match: {r}");
    }
    if refused.is_empty() {
        let hint = match finding.family {
            Family::SignalContext => "the handler did not run, or did not get to the call",
            Family::SharedState => "is it compiled with -g -fsanitize=thread?",
            _ => "is it compiled with -g -fsanitize=address,undefined?",
        };
        println!("  there was no report: {hint}");
    }
    Ok(false)
}

/// Line numbers are compared, so the files must be as they were scanned.
fn unchanged(result: &ScanResult, finding: &Finding) -> Result<(), String> {
    let modified = |p: &Path| p.metadata().and_then(|m| m.modified()).ok();
    let scanned: Option<SystemTime> = modified(&ScanResult::path(Path::new(".")));
    let mut files: Vec<_> = finding.path.iter().map(|e| &e.loc.file).collect();
    files.extend(result.assumption(&finding.assumption).map(|a| &a.loc.file));
    for file in files {
        if modified(Path::new(file)).is_some_and(|m| Some(m) > scanned) {
            return Err(format!("{file} changed after the scan; scan again"));
        }
    }
    Ok(())
}

/// Verifications outlive the scan they were made with: they are kept in a
/// file of their own and put back into later results.
#[derive(Default, Serialize, Deserialize)]
struct Records {
    records: Vec<Record>,
}

#[derive(Serialize, Deserialize)]
struct Record {
    finding: String,
    /// `Finding::code` at the time.
    code: String,
    verification: Verification,
}

/// Marks the findings that were verified and whose code is still the same.
pub fn apply(result: &mut ScanResult, dir: &Path) -> Result<(), String> {
    let known = Records::load(dir)?;
    for f in &mut result.findings {
        let same = |r: &&Record| r.finding == f.id && !f.code.is_empty() && r.code == f.code;
        if let Some(r) = known.records.iter().find(same) {
            f.verification = Some(r.verification.clone());
            f.classification = Classification::VerifiedVulnerability;
        }
    }
    Ok(())
}

impl Records {
    fn path(dir: &Path) -> PathBuf {
        dir.join(".fracture/verified.json")
    }

    fn load(dir: &Path) -> Result<Records, String> {
        let path = Records::path(dir);
        match std::fs::read(&path) {
            Ok(text) => {
                serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Records::default()),
            Err(e) => Err(format!("cannot read {}: {e}", path.display())),
        }
    }

    fn add(mut self, f: &Finding, verification: Verification) -> Records {
        self.records.retain(|r| r.finding != f.id);
        self.records.push(Record {
            finding: f.id.clone(),
            code: f.code.clone(),
            verification,
        });
        self
    }

    fn save(&self, dir: &Path) -> Result<(), String> {
        let path = Records::path(dir);
        let text = serde_json::to_vec_pretty(self).expect("records serialise");
        std::fs::write(&path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
    }
}

/// Fills in `Finding::code`: a hash of every function the finding names, as
/// the compiler sees them. Comments, layout and line numbers do not count.
pub fn mark_code(
    program: &Program,
    assumptions: &[Assumption],
    guarantees: &[Guarantee],
    findings: &mut [Finding],
) {
    let holders: HashMap<_, _> = assumptions.iter().map(|a| (&*a.id, &*a.holder)).collect();
    let providers: HashMap<_, _> = guarantees.iter().map(|g| (&*g.id, &*g.provider)).collect();
    let mut texts: HashMap<String, String> = HashMap::new();
    for f in findings {
        let mut names: BTreeSet<&str> = f.path.iter().map(|e| &*e.func).collect();
        names.insert(&f.violator);
        names.extend(holders.get(&*f.assumption));
        names.extend(f.guarantees.iter().filter_map(|g| providers.get(&**g)));
        let parts: Vec<String> = names
            .into_iter()
            .map(|name| {
                let text = texts
                    .entry(name.into())
                    .or_insert_with(|| code(program, name));
                text.clone()
            })
            .collect();
        let parts: Vec<&str> = parts.iter().map(|p| &**p).collect();
        f.code = format!("{:016x}", crate::families::hash(&parts));
    }
}

/// The name for library functions, else the name and a hash of the body.
fn code(program: &Program, name: &str) -> String {
    fn without_places(v: &mut Value) {
        match v {
            Value::Object(fields) => {
                fields.retain(|k, _| k != "loc" && k != "end_line");
                fields.values_mut().for_each(without_places);
            }
            Value::Array(items) => items.iter_mut().for_each(without_places),
            _ => {}
        }
    }
    let Some(f) = program.find(name) else {
        return name.into();
    };
    let mut body = serde_json::to_value(program.func(f)).expect("FIR serialises");
    without_places(&mut body);
    format!(
        "{name} {:016x}",
        crate::families::hash(&[&body.to_string()])
    )
}
