//! Source excerpts, read from the files as they are on disk now.

use crate::ir::Loc;
use std::collections::HashMap;
use std::time::SystemTime;

/// Longer lines are cut: generated code can hold a whole file in one.
const WIDTH: usize = 160;

pub struct Sources {
    scanned: SystemTime,
    files: HashMap<String, Result<Vec<String>, &'static str>>,
}

impl Sources {
    /// Files changed after `scanned` are not quoted: their line numbers may
    /// no longer fit.
    pub fn new(scanned: SystemTime) -> Sources {
        Sources {
            scanned,
            files: HashMap::new(),
        }
    }

    /// One line as excerpts show it. `None` if there is no such line, or the
    /// file cannot be quoted.
    pub fn line(&mut self, file: &str, line: u32) -> Option<&str> {
        let n = (line as usize).checked_sub(1)?;
        self.lines(file).ok()?.get(n).map(String::as_str)
    }

    fn lines(&mut self, file: &str) -> Result<&[String], &'static str> {
        let scanned = self.scanned;
        let lines = self.files.entry(file.into());
        let lines = lines.or_insert_with(|| read(file, scanned));
        lines.as_deref().map_err(|why| *why)
    }

    /// The line at `loc`, marked, with `around` lines on each side; or one
    /// line saying why there is none.
    pub fn excerpt(&mut self, loc: &Loc, around: usize) -> Vec<String> {
        let lines = match self.lines(&loc.file) {
            Ok(lines) => lines,
            Err(why) => return vec![format!("({why})")],
        };
        let at = loc.line as usize;
        if at == 0 || at > lines.len() {
            return vec!["(no such line in the file)".into()];
        }
        let first = at.saturating_sub(around).max(1);
        let last = (at + around).min(lines.len());
        (first..=last)
            .map(|n| {
                let mark = if n == at { '>' } else { ' ' };
                format!("{mark} {n:>5} | {}", lines[n - 1])
                    .trim_end()
                    .to_string()
            })
            .collect()
    }
}

fn read(file: &str, scanned: SystemTime) -> Result<Vec<String>, &'static str> {
    let missing = |_| "source file cannot be read";
    let changed = std::fs::metadata(file).and_then(|m| m.modified());
    if changed.map_err(missing)? > scanned {
        return Err("source file changed after the scan");
    }
    let bytes = std::fs::read(file).map_err(missing)?;
    let text = String::from_utf8_lossy(&bytes);
    Ok(text.lines().map(clean).collect())
}

/// Analysed code is not trusted: its control characters must not reach the
/// reader's terminal.
pub fn clean(line: &str) -> String {
    let mut out: String = line
        .replace('\t', "    ")
        .chars()
        .map(|c| if c.is_control() { '?' } else { c })
        .take(WIDTH + 1)
        .collect();
    if out.chars().count() > WIDTH {
        out.pop();
        out.push_str("...");
    }
    out
}
