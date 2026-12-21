//! Reading the reports of AddressSanitizer, UndefinedBehaviorSanitizer and
//! ThreadSanitizer.

/// One report. A run can produce several.
#[derive(Debug, Clone, PartialEq)]
pub struct Report {
    /// Such as `AddressSanitizer`.
    pub tool: String,
    /// Such as `double-free`, `SEGV` or `data race`; for undefined behaviour
    /// the whole message.
    pub kind: String,
    /// The faulting address of a `SEGV`, if it is known.
    pub address: Option<u64>,
    /// The tool's own one-line summary.
    pub summary: String,
    pub stacks: Vec<Stack>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Stack {
    /// The line above the frames, such as `freed by thread T0 here:`.
    pub heading: String,
    /// Innermost first.
    pub frames: Vec<Frame>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Frame {
    /// Empty if unknown.
    pub func: String,
    /// File and line, for code with debug information.
    pub at: Option<(String, u32)>,
    /// The sanitizer's runtime or a system library.
    pub runtime: bool,
}

/// The reports in a log file written by process `pid`. A header that names
/// another process is not a report.
pub fn parse(text: &str, pid: u32) -> Vec<Report> {
    let mut reports: Vec<Report> = vec![];
    let mut heading = String::new();
    let mut in_stack = false;
    for line in text.lines() {
        let line: String = line.chars().filter(|c| !c.is_control()).collect();
        let line = line.trim();
        if let Some(report) = header(line, pid) {
            reports.push(report);
            in_stack = false;
            heading = line.to_string();
            continue;
        }
        let Some(report) = reports.last_mut() else {
            continue;
        };
        if let Some(frame) = frame(line) {
            if !in_stack {
                report.stacks.push(Stack {
                    heading: std::mem::take(&mut heading),
                    frames: vec![],
                });
            }
            in_stack = true;
            report
                .stacks
                .last_mut()
                .expect("just added")
                .frames
                .push(frame);
            continue;
        }
        in_stack = false;
        if !line.is_empty() {
            heading = line.to_string();
        }
        // The summary of undefined behaviour does not say what happened.
        let summary = line.strip_prefix("SUMMARY: ");
        if let Some(s) = summary.filter(|s| !s.contains(": undefined-behavior ")) {
            report.summary = s.to_string();
        }
    }
    reports
}

fn header(line: &str, pid: u32) -> Option<Report> {
    let new = |tool: &str, kind: &str, address| {
        Some(Report {
            tool: tool.into(),
            kind: kind.into(),
            address,
            summary: line.into(),
            stacks: vec![],
        })
    };
    if let Some(rest) = line.strip_prefix("WARNING: ThreadSanitizer: ") {
        let kind = rest.strip_suffix(&format!(" (pid={pid})"))?;
        return new("ThreadSanitizer", kind, None);
    }
    if let Some(rest) = line.strip_prefix(&format!("=={pid}==ERROR: ")) {
        let (tool, what) = rest.split_once(": ")?;
        if !tool.ends_with("Sanitizer") {
            return None;
        }
        let address = what
            .strip_prefix("SEGV on unknown address 0x")
            .and_then(|a| u64::from_str_radix(a.split(' ').next()?, 16).ok());
        let kind = if what.starts_with("attempting free on address which was not") {
            "bad-free"
        } else if what.starts_with("requested allocation size") {
            "allocation-size-too-big"
        } else {
            let what = what.strip_prefix("attempting ").unwrap_or(what);
            what.split([' ', ':']).next()?
        };
        return new(tool, kind, address);
    }
    let (place, what) = line.split_once(": runtime error: ")?;
    source(place)?;
    new("UndefinedBehaviorSanitizer", what, None)
}

/// `#1 0x0001 in store /src/a.c:5:3 (prog:arm64+0x884)`. ThreadSanitizer
/// leaves out the address.
fn frame(line: &str) -> Option<Frame> {
    let (n, mut rest) = line.strip_prefix('#')?.split_once(' ')?;
    n.parse::<u32>().ok()?;
    rest = rest.trim();
    if rest.starts_with("0x") {
        match rest.split_once(" in ") {
            Some((_, r)) => rest = r,
            None => return Some(Frame::default()),
        }
    }
    let mut module = "";
    while let Some((before, last)) = rest.rsplit_once(" (").filter(|_| rest.ends_with(')')) {
        rest = before.trim_end();
        module = last;
    }
    let (func, place) = rest.split_once(' ').unwrap_or((rest, ""));
    let func = func.split("+0x").next().unwrap_or(func);
    let at = source(place);
    let runtime = match &at {
        Some((file, _)) => ["libsanitizer/", "compiler-rt/", "sanitizer_common/"]
            .iter()
            .any(|dir| file.contains(dir)),
        None => is_system(module) || is_interceptor(func),
    };
    Some(Frame {
        func: plain_name(func).into(),
        at,
        runtime,
    })
}

/// `file:line` or `file:line:column`.
fn source(place: &str) -> Option<(String, u32)> {
    let (rest, last) = place.rsplit_once(':')?;
    let last = last.parse().ok()?;
    let with_column = rest
        .rsplit_once(':')
        .and_then(|(file, line)| Some((file, line.parse().ok()?)));
    let (file, line) = with_column.unwrap_or((rest, last));
    Some((file.to_string(), line))
}

/// macOS reports name the module without its directory.
fn is_system(module: &str) -> bool {
    const DIRS: [&str; 5] = ["/lib/", "/lib64/", "/usr/lib/", "/usr/lib64/", "/System/"];
    const NAMES: [&str; 8] = [
        "libclang_rt.",
        "libasan.",
        "libtsan.",
        "libubsan.",
        "libsystem_",
        "libdispatch.dylib",
        "libdyld.dylib",
        "dyld:",
    ];
    let name = module.rsplit('/').next().unwrap_or(module);
    DIRS.iter().any(|d| module.starts_with(d)) || NAMES.iter().any(|n| name.starts_with(n))
}

fn is_interceptor(func: &str) -> bool {
    let func = func.trim_start_matches('_');
    ["interceptor_", "asan_", "tsan_", "ubsan_", "sanitizer_"]
        .iter()
        .any(|p| func.starts_with(p))
}

/// The name in the source: without the interceptor's prefix and the suffix a
/// compiler gives to clones, as in `parse.isra.0`.
fn plain_name(func: &str) -> &str {
    let bare = func.trim_start_matches('_').strip_prefix("interceptor_");
    let func = bare.or(func.strip_prefix("wrap_")).unwrap_or(func);
    func.split('.').next().unwrap_or(func)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(func: &str, file: &str, line: u32) -> Frame {
        Frame {
            func: func.into(),
            at: Some((file.into(), line)),
            runtime: false,
        }
    }

    const ASAN: &str = "\
=================================================================
==7==ERROR: AddressSanitizer: attempting double-free on 0x602000000950 in thread T0:
    #0 0x000102e6d368 in free+0x7c (libclang_rt.asan_osx_dynamic.dylib:arm64e+0x41368)
    #1 0x000102660884 in store a.c:5
    #2 0x00018c7fcf8c in start+0x19f8 (dyld:arm64e+0x31f8c)

0x602000000950 is located 0 bytes inside of 8-byte region [0x602000000950,0x602000000958)
freed by thread T0 here:
    #0 0x000102e6d368 in free+0x7c (libclang_rt.asan_osx_dynamic.dylib:arm64e+0x41368)
    #1 0x000102660844 in push a.c:4

SUMMARY: AddressSanitizer: double-free a.c:5 in store
==7==ABORTING
";

    #[test]
    fn address_sanitizer() {
        let reports = parse(ASAN, 7);
        assert_eq!(reports.len(), 1);
        let r = &reports[0];
        assert_eq!((&*r.tool, &*r.kind), ("AddressSanitizer", "double-free"));
        assert_eq!(r.summary, "AddressSanitizer: double-free a.c:5 in store");
        assert_eq!(r.stacks.len(), 2);
        assert!(r.stacks[0].frames[0].runtime);
        assert_eq!(r.stacks[0].frames[0].func, "free");
        assert_eq!(r.stacks[0].frames[1], at("store", "a.c", 5));
        assert_eq!(r.stacks[1].heading, "freed by thread T0 here:");
        assert_eq!(r.stacks[1].frames[1], at("push", "a.c", 4));
    }

    #[test]
    fn a_header_must_name_the_process_that_wrote_the_file() {
        assert!(parse(ASAN, 8).is_empty());
        assert!(parse("WARNING: ThreadSanitizer: data race (pid=7)", 8).is_empty());
        let quoted = format!("the log said {}", ASAN.lines().nth(1).unwrap());
        assert!(parse(&quoted, 7).is_empty());
    }

    /// The Linux form, with full paths and columns.
    #[test]
    fn linux_frames() {
        let text = "\
==7==ERROR: AddressSanitizer: SEGV on unknown address 0x000000000008 (pc 0x1 bp 0x2 sp 0x3 T0)
    #0 0x4a1b in __interceptor_strlen.part.0 (/tmp/prog+0x4a1b)
    #1 0x7f45 in use it /src/my dir/a.c:12:3
    #2 0x7f46 in helper.isra.0 /src/a.c:20
    #3 0x7f47 in main (/tmp/prog+0x7f47) (BuildId: 0a)
    #4 0x7f48 in __libc_start_main (/lib/x86_64-linux-gnu/libc.so.6+0x20)
    #5 0x7f49  (<unknown module>)
"
        .replace("use it", "use");
        let r = &parse(&text, 7)[0];
        assert_eq!((&*r.kind, r.address), ("SEGV", Some(8)));
        let f = &r.stacks[0].frames;
        assert_eq!((&*f[0].func, f[0].runtime), ("strlen", true));
        assert_eq!(f[1], at("use", "/src/my dir/a.c", 12));
        assert_eq!(f[2], at("helper", "/src/a.c", 20));
        assert_eq!((&f[3].at, f[3].runtime), (&None, false));
        assert!(f[4].runtime);
        assert_eq!(f[5], Frame::default());
    }

    #[test]
    fn undefined_behavior_and_what_follows_it() {
        let text = "\
a.c:6:35: runtime error: load of null pointer of type 'char'
    #0 0x0001045b86a0 in get a.c:6

SUMMARY: UndefinedBehaviorSanitizer: undefined-behavior a.c:6:35
==7==ERROR: UndefinedBehaviorSanitizer: SEGV on unknown address 0x000000000000 (pc 0x1 T1)
==7==Hint: address points to the zero page.
    #0 0x0001045b86b0 in get a.c:6
SUMMARY: UndefinedBehaviorSanitizer: SEGV a.c:6 in get
";
        let r = parse(text, 7);
        assert_eq!(r.len(), 2);
        assert_eq!(r[0].kind, "load of null pointer of type 'char'");
        assert_eq!(r[0].summary, text.lines().next().unwrap());
        assert_eq!(r[0].stacks[0].frames, [at("get", "a.c", 6)]);
        assert_eq!((&*r[1].kind, r[1].address), ("SEGV", Some(0)));
    }

    #[test]
    fn thread_sanitizer() {
        let text = "\
==================
WARNING: ThreadSanitizer: data race (pid=7)
  Write of size 4 at 0x000102b14000 by thread T2:
    #0 set a.c:9 (prog:arm64+0x100000a10)

  Previous read of size 4 at 0x000102b14000 by thread T1:
    #0 get a.c:4 (prog:arm64+0x100000a00)

  Thread T2 (tid=1, running) created by main thread at:
    #0 pthread_create <null> (libclang_rt.tsan_osx_dynamic.dylib:arm64e+0x2f0)
SUMMARY: ThreadSanitizer: data race a.c:9 in set
";
        let r = &parse(text, 7)[0];
        assert_eq!(r.kind, "data race");
        assert_eq!(r.stacks.len(), 3);
        assert_eq!(r.stacks[0].frames, [at("set", "a.c", 9)]);
        assert!(r.stacks[1].heading.starts_with("Previous read of size"));
        assert!(r.stacks[2].frames[0].runtime);
    }
}
