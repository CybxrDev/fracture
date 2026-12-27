//! Reports for people: plain text and Markdown.

use super::source::Sources;
use super::{count, skipped, Group, Report};
use crate::contract::*;
use crate::ir::Loc;
use crate::scan::NOT_C;
use std::io::{Result, Write};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

#[derive(Debug, Clone, Copy, PartialEq, clap::ValueEnum)]
pub enum Format {
    Text,
    Markdown,
    Json,
}

/// Members of a group listed under the best one, unless all are asked for.
const LISTED: usize = 3;

/// Writes the groups and a summary. `all_members` lists every finding of
/// each group. `scanned` is when the result was saved.
pub fn render(
    out: &mut impl Write,
    report: &Report,
    markdown: bool,
    all_members: bool,
    scanned: SystemTime,
) -> Result<()> {
    let mut page = Page {
        out,
        report,
        markdown,
        sources: Sources::new(scanned),
        cwd: std::env::current_dir().unwrap_or_default(),
    };
    if markdown {
        writeln!(page.out, "# Fracture report\n")?;
    }
    for (group, n) in report.groups.iter().zip(1..) {
        page.group(n, group, all_members)?;
    }
    page.summary()
}

struct Page<'r, 'a, W> {
    out: &'r mut W,
    report: &'r Report<'a>,
    markdown: bool,
    sources: Sources,
    cwd: PathBuf,
}

impl<W: Write> Page<'_, '_, W> {
    fn group(&mut self, n: usize, group: &Group, all_members: bool) -> Result<()> {
        let f = group.members[0];
        let class = match f.classification {
            Classification::PotentialIssue => "potential issue",
            Classification::StrongCandidate => "strong candidate",
            Classification::VerifiedVulnerability => "verified vulnerability",
        };
        if self.markdown {
            writeln!(self.out, "## {n}. {}\n", f.title)?;
        } else {
            writeln!(self.out, "{n}. {}", f.title)?;
        }
        self.field("Finding", &format!("{} [{}] {class}", f.id, f.family))?;
        if let Some(a) = self.report.assumption(f) {
            self.field("Assumption", &a.statement)?;
            let origin = format!("`{}` at {}", a.holder, self.place(&a.loc));
            self.field("Relied on by", &origin)?;
            let excerpt = self.sources.excerpt(&a.loc, 2);
            self.block(&excerpt)?;
        }
        self.field("Not guaranteed by", &self.report.not_guaranteed_by(f))?;
        for g in self.report.guarantees(f) {
            self.field("What is known", &g.statement)?;
        }
        let cwe = f.cwe.map(|n| format!(" (CWE-{n})")).unwrap_or_default();
        self.field("Why it matters", &format!("{}{cwe}", f.why))?;
        let factors: Vec<_> = f
            .factors
            .iter()
            .map(|x| format!("{:.2} {}", x.value, x.name))
            .collect();
        let reasons = match factors.is_empty() {
            true => String::new(),
            false => format!(" = {}", factors.join(" x ")),
        };
        self.field("Confidence", &format!("{:.2}{reasons}", f.confidence))?;
        let verification = match &f.verification {
            Some(v) => format!("confirmed by {}: {}", v.tool, v.report),
            None => "none, found by static analysis only".into(),
        };
        self.field("Verification", &verification)?;
        if !f.path.is_empty() {
            self.field("Path", &count(f.path.len(), "step"))?;
            let mut lines = vec![];
            for (e, n) in f.path.iter().zip(1..) {
                let place = self.place(&e.loc);
                lines.push(format!("{n}. {place} in {}: {}", e.func, e.note));
                lines.extend(self.sources.excerpt(&e.loc, 0));
            }
            self.block(&lines)?;
        }
        self.members(group, all_members)?;
        writeln!(self.out)
    }

    /// The findings of a group other than the one shown in full.
    fn members(&mut self, group: &Group, all: bool) -> Result<()> {
        let others = &group.members[1..];
        if others.is_empty() {
            return Ok(());
        }
        let about = self.report.about(group);
        self.field(
            "Same cause",
            &format!("{} more about {about}", others.len()),
        )?;
        let listed = if all { others.len() } else { LISTED };
        let mut lines = vec![];
        for f in others.iter().take(listed) {
            let place = match self.report.assumption(f) {
                Some(a) => self.place(&a.loc),
                None => String::new(),
            };
            lines.push(format!("{} {:.2} {place} {}", f.id, f.confidence, f.title));
        }
        if others.len() > listed {
            let id = &group.members[0].id;
            let more = others.len() - listed;
            lines.push(format!("and {more} more: fracture report --finding {id}"));
        }
        self.block(&lines)
    }

    fn field(&mut self, label: &str, value: &str) -> Result<()> {
        if self.markdown {
            writeln!(self.out, "- **{label}:** {value}")
        } else {
            let label = format!("{label}:");
            writeln!(self.out, "   {label:<18} {value}")
        }
    }

    /// Literal lines. None of them can start with a Markdown fence.
    fn block(&mut self, lines: &[String]) -> Result<()> {
        if self.markdown {
            writeln!(self.out, "\n```text\n{}\n```\n", lines.join("\n"))
        } else {
            lines
                .iter()
                .try_for_each(|l| writeln!(self.out, "      {l}"))
        }
    }

    /// `file:line`, relative to the working directory if the file is in it.
    fn place(&self, loc: &Loc) -> String {
        let file = Path::new(&loc.file);
        let shown = file.strip_prefix(&self.cwd).unwrap_or(file);
        format!("{}:{}", shown.display(), loc.line)
    }

    fn summary(&mut self) -> Result<()> {
        let r = self.report.result;
        if self.markdown {
            writeln!(self.out, "## Summary\n")?;
        }
        let bullet = if self.markdown { "- " } else { "" };
        for u in r.units.iter().filter(|u| !u.diagnostics.is_empty()) {
            let more = match u.diagnostics.len() {
                1 => String::new(),
                n => format!(" (and {})", count(n - 1, "more error")),
            };
            let first = &u.diagnostics[0];
            writeln!(self.out, "{bullet}partial: {}: {first}{more}", u.file)?;
        }
        for f in r.failed.iter().filter(|f| f.reason != NOT_C) {
            writeln!(self.out, "{bullet}not analysed: {}: {}", f.file, f.reason)?;
        }
        if let n @ 1.. = skipped(r) {
            let files = count(n, "C++ file");
            writeln!(self.out, "{bullet}not analysed: {files}: {NOT_C}")?;
        }
        if !r.families.is_empty() && r.families.len() < Family::ALL.len() {
            let names: Vec<_> = r.families.iter().map(|f| f.name()).collect();
            let names = names.join(", ");
            writeln!(self.out, "{bullet}Only these families ran: {names}")?;
        }
        let hidden = self.report.hidden;
        if hidden.by_filter > 0 {
            let n = count(hidden.by_filter, "other finding");
            writeln!(self.out, "{bullet}Not selected: {n}")?;
        }
        if hidden.by_limit > 0 {
            let findings = count(hidden.by_limit, "finding");
            let groups = count(hidden.groups_by_limit, "lower ranked group");
            writeln!(
                self.out,
                "{bullet}Not shown: {findings} in {groups} (`--limit 0` shows all)"
            )?;
        }
        let with = |s| r.assumptions.iter().filter(|a| a.status == s).count();
        writeln!(
            self.out,
            "{bullet}{} in {}; {} in {}; {} ({} satisfied, {} mismatched, {} unknown)",
            count(self.report.findings().count(), "finding"),
            count(self.report.groups.len(), "group"),
            count(r.functions, "function"),
            count(r.units.len(), "file"),
            count(r.assumptions.len(), "assumption"),
            with(Status::Satisfied),
            with(Status::Mismatched),
            with(Status::Unknown),
        )
    }
}
