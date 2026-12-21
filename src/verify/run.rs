//! Running the user's command in the sandbox and collecting what sanitizers
//! wrote about it.

use super::matching::SIGNAL_CALL;
use super::sanitizer::{self, Frame, Report, Stack};
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{Duration, Instant};

/// The rules are this script and nothing else: it is part of the binary, so
/// an installed `fracture` needs no copy of the repository.
const SANDBOX: &str = include_str!("../../scripts/sandboxed");
const SHIM: &str = include_str!("shim.c");

/// Larger logs are not read.
const MAX_LOG: u64 = 64 << 20;

pub struct Runner {
    /// The command runs here and can read it.
    cwd: PathBuf,
    /// The only directory the command can write to, `.fracture/verify`.
    dir: PathBuf,
    /// Where sanitizers write, inside `dir`.
    reports: PathBuf,
    /// The built shim. Not in `dir`: the command could replace it by a link,
    /// and the next build would follow that out of the sandbox.
    shim: PathBuf,
    sandbox: bool,
    timeout: Duration,
}

/// What [`SHIM`] does.
pub enum Shim<'a> {
    /// Make this allocation fail, counting from 1.
    FailAllocation(u32),
    /// Watch for calls of this function in signal handlers.
    SignalCalls(&'a str),
}

pub struct Outcome {
    pub reports: Vec<Report>,
    /// How the command ended, in words.
    pub ended: String,
    /// The shim was asked for and made an allocation fail.
    pub allocation_failed: bool,
}

impl Runner {
    pub fn new(sandbox: bool, timeout: Duration) -> Result<Runner, String> {
        let cwd = std::env::current_dir().and_then(|d| d.canonicalize());
        let cwd = cwd.map_err(|e| format!("cannot find the working directory: {e}"))?;
        // The sandbox rules quote this path.
        if cwd.to_str().map_or(true, |s| s.contains(['"', '\\', '\n'])) {
            return Err("the path of the working directory has unusual characters".into());
        }
        let home = std::env::var_os("HOME").and_then(|h| Path::new(&h).canonicalize().ok());
        if sandbox && home.map_or(true, |h| h.starts_with(&cwd)) {
            return Err(
                "the sandbox lets the command read the working directory, and yours contains \
                 your home directory; scan and verify in the project's directory"
                    .into(),
            );
        }
        let dir = cwd.join(".fracture/verify");
        let io = |e: std::io::Error| format!("cannot prepare {}: {e}", dir.display());
        std::fs::create_dir_all(&dir).map_err(io)?;
        if dir.canonicalize().map_err(io)? != dir {
            return Err(format!("{} is behind a symbolic link", dir.display()));
        }
        std::fs::remove_dir_all(&dir).map_err(io)?;
        let reports = dir.join("reports");
        std::fs::create_dir_all(&reports).map_err(io)?;
        let shim = cwd.join(".fracture/shim");
        if shim.symlink_metadata().is_ok() {
            std::fs::remove_dir_all(&shim).map_err(io)?;
        }
        std::fs::create_dir(&shim).map_err(io)?;
        Ok(Runner {
            cwd,
            dir,
            reports,
            shim,
            sandbox,
            timeout,
        })
    }

    pub fn reports(&self) -> &Path {
        &self.reports
    }

    /// Runs the user's command once.
    pub fn run(&self, command: &[String], shim: Option<Shim>) -> Result<Outcome, String> {
        let io = |e: std::io::Error| format!("cannot prepare {}: {e}", self.reports.display());
        std::fs::remove_dir_all(&self.reports).map_err(io)?;
        std::fs::create_dir(&self.reports).map_err(io)?;
        let mut line = self.sanitizer_options();
        if let Some(shim) = &shim {
            line.push(format!("FRACTURE_SHIM_DIR={}", self.reports.display()));
            line.push(format!(
                "DYLD_INSERT_LIBRARIES={}",
                self.build(shim)?.display()
            ));
            if let Shim::FailAllocation(n) = shim {
                line.push(format!("FRACTURE_FAIL_ALLOC={n}"));
            }
        }
        line.extend_from_slice(command);
        let mut child = self.command(&line);
        // A program in the background cannot read the terminal.
        if std::io::stdin().is_terminal() || matches!(shim, Some(Shim::FailAllocation(_))) {
            child.stdin(Stdio::null());
        }
        let ended = self.wait(child)?;
        if shim.is_some() && self.files("loaded").is_empty() {
            return Err(format!(
                "the check could not be loaded into the command ({ended}). macOS does not load \
                 it into system programs or what they start: name your program directly, not \
                 through `sh` or `make`"
            ));
        }
        let mut reports = vec![];
        for (pid, text) in self.files("report") {
            reports.extend(sanitizer::parse(&text, pid));
        }
        if let Some(Shim::SignalCalls(function)) = shim {
            for (_, text) in self.files("signal") {
                for stack in text.split("\n\n").filter(|s| !s.trim().is_empty()) {
                    reports.push(self.signal_report(function, stack)?);
                }
            }
        }
        Ok(Outcome {
            reports,
            ended,
            allocation_failed: !self.files("failed").is_empty(),
        })
    }

    /// Reports go to files, one for each process, and not to the command's
    /// output, where it could print anything. The user's options stay in
    /// force unless they conflict with that.
    fn sanitizer_options(&self) -> Vec<String> {
        let log = format!("log_path=\"{}\"", self.reports.join("report").display());
        ["ASAN_OPTIONS", "UBSAN_OPTIONS", "TSAN_OPTIONS"]
            .iter()
            .map(|name| {
                let own = std::env::var(name).unwrap_or_default();
                format!(
                    "{name}={own}:{log}:log_exe_name=0:log_suffix=:symbolize=1:abort_on_error=0:print_stacktrace=1"
                )
            })
            .collect()
    }

    /// `line` is assignments and a command, as `env` takes them. It starts in
    /// the working directory.
    fn command(&self, line: &[String]) -> Command {
        let inner = ": > \"$0/started\" && cd \"$1\" && shift && exec /usr/bin/env \"$@\"";
        let mut c = Command::new("/bin/sh");
        if self.sandbox {
            // The script takes the directory above its own as the project.
            c.args(["-c", SANDBOX])
                .arg(self.cwd.join(".fracture/sandboxed"));
            c.arg(&self.dir).arg("/bin/sh");
        }
        c.args(["-c", inner])
            .arg(&self.dir)
            .arg(&self.cwd)
            .args(line);
        c
    }

    fn wait(&self, mut command: Command) -> Result<String, String> {
        use std::os::unix::process::ExitStatusExt;
        let started = self.dir.join("started");
        let _ = std::fs::remove_file(&started);
        let status = in_group(&mut command, self.timeout)?;
        if !started.exists() {
            return Err(match self.sandbox {
                true => "the sandbox did not start, so nothing was run. To run the command \
                         with your own rights instead, give --no-sandbox"
                    .into(),
                false => "the command could not be started".into(),
            });
        }
        Ok(match status {
            None => format!("stopped after {} s", self.timeout.as_secs()),
            Some(s) => match (s.code(), s.signal()) {
                (Some(code), _) => format!("exit code {code}"),
                (_, Some(signal)) => format!("killed by signal {signal}"),
                _ => "ended".into(),
            },
        })
    }

    /// Content of the regular files `NAME.PID` in the reports directory.
    fn files(&self, name: &str) -> Vec<(u32, String)> {
        let entries = std::fs::read_dir(&self.reports).into_iter().flatten();
        let mut found: Vec<_> = entries
            .flatten()
            .filter_map(|e| {
                let file = e.file_name().into_string().ok()?;
                let pid = file.strip_prefix(name)?.strip_prefix('.')?.parse().ok()?;
                let meta = e.metadata().ok()?;
                let usable = meta.is_file() && meta.len() <= MAX_LOG;
                let bytes = usable.then(|| std::fs::read(e.path()).ok())??;
                Some((pid, String::from_utf8_lossy(&bytes).into_owned()))
            })
            .collect();
        found.sort();
        found
    }

    /// Compiles the shim, once: every run of a `Runner` needs the same. This
    /// is Fracture's code, not the target's.
    fn build(&self, shim: &Shim) -> Result<PathBuf, String> {
        if !cfg!(target_os = "macos") {
            return Err("this check only works on macOS so far".into());
        }
        let library = self.shim.join("shim.dylib");
        if library.exists() {
            return Ok(library);
        }
        let source = self.shim.join("shim.c");
        std::fs::write(&source, SHIM)
            .map_err(|e| format!("cannot write {}: {e}", source.display()))?;
        let compile = |defines: &[String]| {
            Command::new("cc")
                .args(["-O1", "-w", "-dynamiclib", "-o"])
                .arg(&library)
                .args(defines)
                .arg(&source)
                .output()
                .map_err(|e| format!("cannot run cc, which this check needs: {e}"))
        };
        let out = match shim {
            Shim::FailAllocation(_) => compile(&["-DFAIL_ALLOC".into()])?,
            Shim::SignalCalls(function) => {
                if !function
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    return Err(format!(
                        "`{function}` is not the name of a library function"
                    ));
                }
                let symbol = format!("-DUNSAFE_CALL=\"_{function}\"");
                let alias = format!("-DUNSAFE_CALL_ALIAS=\"_{function}$DARWIN_EXTSN\"");
                let out = compile(&[symbol.clone(), alias])?;
                match out.status.success() {
                    true => out,
                    false => compile(&[symbol])?,
                }
            }
        };
        if out.status.success() {
            return Ok(library);
        }
        let error = String::from_utf8_lossy(&out.stderr);
        Err(match shim {
            Shim::SignalCalls(f) => {
                format!("calls of `{f}` cannot be watched: is it a system function?\n{error}")
            }
            _ => format!("cannot build the check: {error}"),
        })
    }

    /// Turns the lines the shim wrote for one stack into a report. `atos`
    /// reads the target's files, so it runs in the sandbox as well.
    fn signal_report(&self, function: &str, stack: &str) -> Result<Report, String> {
        let mut frames = vec![Frame {
            func: function.into(),
            at: None,
            runtime: true,
        }];
        for line in stack.lines() {
            let parts: Vec<_> = line.split('\t').collect();
            let [image, load, address] = parts[..] else {
                return Err("the record of a signal handler's calls is damaged".into());
            };
            let atos = ["_=", "/usr/bin/atos", "-o", image, "-l", load, address];
            let out = self
                .command(&atos.map(String::from))
                .stdin(Stdio::null())
                .output();
            let out = out.map_err(|e| format!("cannot run sh: {e}"))?;
            frames.push(atos_frame(String::from_utf8_lossy(&out.stdout).trim()));
        }
        let last = frames.last().map_or("", |f| &f.func);
        Ok(Report {
            tool: "signal handler check".into(),
            kind: SIGNAL_CALL.into(),
            address: None,
            summary: format!("`{function}` was called while signal handler `{last}` ran"),
            stacks: vec![Stack {
                heading: String::new(),
                frames,
            }],
        })
    }
}

/// `log_line (in noted) (log.c:10)`
fn atos_frame(line: &str) -> Frame {
    let at = line
        .rsplit_once(" (")
        .and_then(|(_, place)| place.strip_suffix(')')?.rsplit_once(':'))
        .and_then(|(file, line)| Some((file.to_string(), line.parse().ok()?)));
    Frame {
        func: line.split(' ').next().unwrap_or_default().into(),
        at,
        runtime: false,
    }
}

/// Runs a command in its own process group, so that everything it starts can
/// be stopped. `None` if it was still running after `timeout`.
pub(crate) fn in_group(
    command: &mut Command,
    timeout: Duration,
) -> Result<Option<std::process::ExitStatus>, String> {
    use std::os::unix::process::CommandExt;
    command.process_group(0);
    stop_with_us();
    let mut child = command.spawn().map_err(|e| format!("cannot run sh: {e}"))?;
    let group = child.id() as i32;
    GROUP.store(group, Ordering::SeqCst);
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(10));
            }
            _ => break None,
        }
    };
    // SAFETY: plain system call. The group is ours: we made it above.
    unsafe { kill(-group, SIGKILL) };
    GROUP.store(0, Ordering::SeqCst);
    let _ = child.wait();
    Ok(status)
}

const SIGKILL: i32 = 9;
/// The process group of the running command, or 0.
static GROUP: AtomicI32 = AtomicI32::new(0);

extern "C" {
    fn kill(pid: i32, signal: i32) -> i32;
    fn signal(signal: i32, handler: extern "C" fn(i32)) -> usize;
    fn _exit(code: i32) -> !;
}

/// The command is not in our process group, so Ctrl-C does not reach it.
fn stop_with_us() {
    extern "C" fn stop(signal: i32) {
        let group = GROUP.load(Ordering::SeqCst);
        // SAFETY: both functions may be called in a signal handler.
        unsafe {
            if group > 0 {
                kill(-group, SIGKILL);
            }
            _exit(128 + signal)
        }
    }
    // SAFETY: the handler only uses an atomic and calls safe in a handler.
    // 1, 2 and 15 are SIGHUP, SIGINT and SIGTERM everywhere.
    unsafe {
        for n in [1, 2, 15] {
            signal(n, stop);
        }
    }
}
