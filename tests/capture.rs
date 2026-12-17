//! `fracture capture` on small Makefile projects, and scanning what it wrote.
//!
//! Builds run through `scripts/sandboxed`, like those of any analysed
//! project. Scans do not run project code and use the real C frontend.

use fracture::scan::ScanResult;
use serde_json::Value;
use std::collections::BTreeSet;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FRACTURE: &str = env!("CARGO_BIN_EXE_fracture");

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// A fresh project directory, somewhere the sandbox accepts.
fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = root().join("build/capture-tests").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    for (file, text) in files {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, text).unwrap();
        if text.starts_with("#!") {
            std::fs::set_permissions(&path, PermissionsExt::from_mode(0o755)).unwrap();
        }
    }
    dir
}

fn sandboxed(dir: &Path, cmd: &[&str]) -> Command {
    let mut c = Command::new(root().join("scripts/sandboxed"));
    c.arg(dir).args(cmd);
    for var in ["CC", "MAKEFLAGS", "MFLAGS", "MAKELEVEL"] {
        c.env_remove(var);
    }
    c
}

fn output(mut c: Command) -> Output {
    c.output().unwrap()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// Captures a build that must succeed.
fn capture(dir: &Path, build: &[&str]) -> Vec<Value> {
    let o = output(sandboxed(
        dir,
        &[&[FRACTURE, "capture", "--"], build].concat(),
    ));
    assert!(o.status.success(), "{}", stderr(&o));
    database(dir)
}

fn database(dir: &Path) -> Vec<Value> {
    let text = std::fs::read(dir.join(".fracture/compile_commands.json")).unwrap();
    serde_json::from_slice(&text).unwrap()
}

/// Every command as `directory below the project: arguments`.
fn commands(dir: &Path, db: &[Value]) -> BTreeSet<String> {
    let below = |e: &Value| {
        let d = Path::new(e["directory"].as_str().unwrap());
        d.strip_prefix(dir).unwrap().display().to_string()
    };
    db.iter()
        .map(|e| format!("{}: {}", below(e), arguments(e).join(" ")))
        .collect()
}

fn arguments(e: &Value) -> Vec<&str> {
    let args = e["arguments"].as_array().unwrap();
    args.iter().map(|a| a.as_str().unwrap()).collect()
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

fn scan(dir: &Path, frontend: Option<&Path>, args: &[&str]) -> Output {
    let mut c = Command::new(FRACTURE);
    c.current_dir(dir).arg("scan").args(args).arg(".");
    if let Some(f) = frontend {
        c.env("FRACTURE_CLANG", f);
    }
    output(c)
}

fn scan_json(dir: &Path, frontend: Option<&Path>) -> ScanResult {
    let o = scan(dir, frontend, &["--json"]);
    assert!(o.status.success(), "{}", stderr(&o));
    serde_json::from_slice(&o.stdout).unwrap()
}

/// Names of the analysed files.
fn units(r: &ScanResult) -> Vec<String> {
    let mut names: Vec<String> = r.units.iter().map(|u| u.file.clone()).collect();
    names.sort();
    names
        .iter()
        .map(|f| f.rsplit('/').next().unwrap().to_string())
        .collect()
}

/// A project with a `configure` that probes the compiler, a library built by
/// recursive make, and headers and macros only its own flags provide.
const CONFIGURED: &[(&str, &str)] = &[
    (
        "configure",
        "#!/bin/sh
set -e
CC=${CC:-cc}
echo 'int main(void){return 0;}' > conftest.c
$CC -o conftest conftest.c 2> conftest.err
test ! -s conftest.err
rm -f conftest conftest.c conftest.err
sed \"s|@CC@|$CC|\" Makefile.in > Makefile
sed \"s|@CC@|$CC|\" lib/Makefile.in > lib/Makefile
",
    ),
    (
        "Makefile.in",
        "CC = @CC@
prog: main.c lib/libu.a
\t$(CC) -Ilib/include main.c lib/libu.a -o prog
lib/libu.a: FORCE
\tcd lib && $(MAKE) libu.a
clean:
\trm -f prog lib/*.o lib/libu.a
FORCE:
",
    ),
    (
        "lib/Makefile.in",
        "CC = @CC@
libu.a: util.o
\tar rc $@ util.o
.c.o:
\t$(CC) -Iinclude -DLIMIT=4 -c $< -o $@
",
    ),
    ("lib/include/util.h", "int *get(int);\n"),
    (
        "lib/util.c",
        "#include \"util.h\"
static int v[LIMIT];
int *get(int i) { if (i >= LIMIT) return 0; return &v[i]; }
",
    ),
    (
        "main.c",
        "#include \"util.h\"\nint main(int c, char **v) { (void)v; return *get(c); }\n",
    ),
];

#[test]
fn configure_and_recursive_make() {
    let dir = project("configured", CONFIGURED);
    let db = capture(&dir, &["sh", "-c", "./configure && make"]);
    assert_eq!(
        commands(&dir, &db),
        set(&[
            ": cc -c -Ilib/include main.c",
            "lib: cc -Iinclude -DLIMIT=4 -c util.c -o util.o",
        ])
    );
    assert!(dir.join("prog").is_file());

    // The scan needs the recorded flags and directories to understand either
    // file, and the finding needs both.
    let r = scan_json(&dir, None);
    assert_eq!(units(&r), ["util.c", "main.c"]);
    assert!(r.failed.is_empty());
    assert!(
        r.units.iter().all(|u| u.diagnostics.is_empty()),
        "{:?}",
        r.units
    );
    assert_eq!(r.findings.len(), 1);

    // Each command works again when run where it says.
    std::fs::remove_file(dir.join("lib/util.o")).unwrap();
    for e in &db {
        let line = arguments(e);
        let cd = [
            "sh",
            "-c",
            "cd \"$0\" && \"$@\"",
            e["directory"].as_str().unwrap(),
        ];
        let o = output(sandboxed(&dir, &[&cd[..], &line].concat()));
        assert!(o.status.success(), "{}", stderr(&o));
    }
    assert!(dir.join("lib/util.o").is_file());
}

#[test]
fn a_compiler_named_by_path_in_cc() {
    let dir = project("cc-path", CONFIGURED);
    let mut c = sandboxed(
        &dir,
        &[FRACTURE, "capture", "--", "sh", "-c", "./configure && make"],
    );
    c.env("CC", "/usr/bin/cc -DFROM_ENV");
    let o = output(c);
    assert!(o.status.success(), "{}", stderr(&o));
    let want = set(&[
        ": /usr/bin/cc -c -DFROM_ENV -Ilib/include main.c",
        "lib: /usr/bin/cc -DFROM_ENV -Iinclude -DLIMIT=4 -c util.c -o util.o",
    ]);
    assert_eq!(commands(&dir, &database(&dir)), want);

    // `configure` has put the shim's path into the Makefile. It must keep
    // working without a capture, and record again in a new one.
    let o = output(sandboxed(&dir, &["sh", "-c", "make clean && make"]));
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(commands(&dir, &database(&dir)), want);
    let db = capture(&dir, &["sh", "-c", "make clean && make"]);
    assert_eq!(commands(&dir, &db), want);

    let db = capture(&dir, &["make", "-B", "CC=/usr/bin/cc -DARG"]);
    assert_eq!(
        commands(&dir, &db),
        set(&[
            ": /usr/bin/cc -c -DARG -Ilib/include main.c",
            "lib: /usr/bin/cc -DARG -Iinclude -DLIMIT=4 -c util.c -o util.o",
        ])
    );
}

#[test]
fn parallel_make_records_every_file() {
    let mut files: Vec<(String, String)> = (0..40)
        .map(|i| {
            (
                format!("f{i}.c"),
                format!("int f{i}(void) {{ return N; }}\n"),
            )
        })
        .collect();
    let objects: Vec<String> = (0..40).map(|i| format!("f{i}.o")).collect();
    files.push((
        "Makefile".into(),
        format!(
            "all: {}\nf%.o: f%.c\n\t$(CC) -DN=$* -c $< -o $@\n",
            objects.join(" ")
        ),
    ));
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let dir = project("parallel", &files);
    let db = capture(&dir, &["make", "-j8"]);
    let want = (0..40).map(|i| format!(": cc -DN={i} -c f{i}.c -o f{i}.o"));
    assert_eq!(commands(&dir, &db), want.collect());
    assert_eq!(db.len(), 40);
    // More than one frontend batch.
    assert_eq!(scan_json(&dir, None).units.len(), 40);
}

#[test]
fn several_sources_and_response_files() {
    let dir = project(
        "sources",
        &[
            (
                "Makefile",
                "all:
\tprintf '%s' '-DNAME=\"a b\" -Iinc' > flags.rsp
\tprintf '%s' '@flags.rsp b.c' > all.rsp
\t$(CC) a.c @all.rsp -o prog
\trm flags.rsp all.rsp
",
            ),
            ("inc/n.h", "extern const char *name;\n"),
            (
                "a.c",
                "#include \"n.h\"\nint main(void) { return name[0] != 'a'; }\n",
            ),
            (
                "b.c",
                "#include \"n.h\"\n#define S(x) #x\n#define T(x) S(x)\nconst char *name = T(NAME);\n",
            ),
        ],
    );
    // The quotes are GCC's to remove, so NAME is `a b`.
    let db = capture(&dir, &["make"]);
    assert_eq!(
        commands(&dir, &db),
        set(&[
            ": cc -c a.c -DNAME=a b -Iinc",
            ": cc -c -DNAME=a b -Iinc b.c"
        ])
    );
    let r = scan_json(&dir, None);
    assert_eq!(units(&r), ["a.c", "b.c"]);
    assert!(r.units.iter().all(|u| u.diagnostics.is_empty()));
}

/// A stand-in compiler that shows everything a compiler could notice.
#[test]
fn the_build_cannot_tell() {
    let tell = "#!/bin/sh
echo \"$0|$PWD|$PATH|$FLAGS\"
for a; do echo \"<$a>\"; done
cat
echo oops >&2
exit 3
";
    let make = "all:\n\t@echo in | $(CC) -c 'a b.c' '' -DX=\"q\\\"\" ; echo $$?; echo in | mycc x.c; echo $$?; exit 5\n";
    let dir = project(
        "same",
        &[
            ("tools/mycc", tell),
            // Hands over to the next one on PATH, like a guard script.
            ("Makefile", make),
            ("a b.c", ""),
            ("x.c", ""),
        ],
    );
    let run = |capture: &[&str]| {
        let line = [capture, &["make"][..]].concat();
        let mut c = sandboxed(&dir, &line);
        let path = std::env::var("PATH").unwrap();
        c.env("PATH", format!("{}/tools:{path}", dir.display()));
        // Unusual name, found through PATH.
        c.env("CC", "mycc -DFIRST").env("FLAGS", "-O2");
        output(c)
    };
    let plain = run(&[]);
    let captured = run(&[FRACTURE, "capture", "--"]);
    assert_eq!(
        String::from_utf8_lossy(&plain.stdout),
        String::from_utf8_lossy(&captured.stdout)
    );
    assert!(plain.stdout.len() > 100);
    // `make` turns the recipe's failure into 2.
    assert_eq!(plain.status.code(), Some(2));
    assert_eq!(captured.status.code(), Some(2));
    let own: String = stderr(&captured)
        .lines()
        .filter(|l| !l.starts_with("fracture: "))
        .map(|l| format!("{l}\n"))
        .collect();
    assert_eq!(stderr(&plain), own);
    // What was compiled before the failure is still recorded.
    assert_eq!(
        commands(&dir, &database(&dir)),
        set(&[": mycc -DFIRST -c a b.c  -DX=q\"", ": mycc -c x.c"])
    );
}

#[test]
fn tools_first_on_path_stay_and_missing_compilers_stay_missing() {
    let guard = "#!/bin/sh\necho guarded\n";
    let next = "#!/bin/sh\nPATH=${PATH#*guard:} exec cc \"$@\"\n";
    let dir = project(
        "guard",
        &[
            ("guard/rm", guard),
            ("guard/tcc", next),
            ("a.c", "int a;\n"),
        ],
    );
    let build = "rm a.c; tcc -c a.c && command -v no-such-gcc || echo none";
    let mut c = sandboxed(&dir, &[FRACTURE, "capture", "--", "sh", "-c", build]);
    let path = std::env::var("PATH").unwrap();
    c.env("PATH", format!("{}/guard:{path}", dir.display()));
    let o = output(c);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "guarded\nnone\n");
    assert_eq!(commands(&dir, &database(&dir)), set(&[": tcc -c a.c"]));
}

#[test]
fn a_build_that_compiles_nothing_keeps_the_database() {
    let dir = project(
        "nothing",
        &[
            (
                "Makefile",
                "all: a.o b.o\nyy.o:\n\techo 'int y;' > yy.c; $(CC) -c yy.c a.c; rm yy.c\n",
            ),
            ("a.c", "int a;\n"),
            ("b.c", "int b;\n"),
        ],
    );
    let run = |build: &[&str]| {
        output(sandboxed(
            &dir,
            &[&[FRACTURE, "capture", "--"], build].concat(),
        ))
    };
    assert_eq!(capture(&dir, &["make"]).len(), 2);
    let o = run(&["make"]);
    assert!(o.status.success());
    assert!(
        stderr(&o).contains("no C compile was captured"),
        "{}",
        stderr(&o)
    );
    assert_eq!(database(&dir).len(), 2);

    let o = run(&["make", "yy.o"]);
    let text = stderr(&o);
    assert!(text.contains("yy.c: the build deleted it"), "{text}");
    assert!(
        text.contains("also had 1 files") && text.contains("b.c"),
        "{text}"
    );
    assert_eq!(run(&["sh", "-c", "exit 7"]).status.code(), Some(7));
}

const BAD: &[(&str, &str)] = &[
    ("ok.c", "int ok(void) { return 0; }\n"),
    (
        "broken.c",
        "int first(void) { return 0; }\nint second(void) { return nope + nada; }\n",
    ),
    ("crash.c", "int crash(void) { return 0; }\n"),
];

/// The real frontend, except that it dies when given `crash.c`.
fn crashing_frontend(dir: &Path) -> PathBuf {
    let real = fracture::frontend::locate().expect("these tests need the C frontend");
    let text = format!(
        "#!/bin/sh
for a; do case $a in */crash.c) echo 'Stack dump:' >&2; kill -SEGV $$;; esac; done
exec '{}' \"$@\"
",
        real.canonicalize().unwrap().display()
    );
    let path = dir.join("frontend.sh");
    std::fs::write(&path, text).unwrap();
    std::fs::set_permissions(&path, PermissionsExt::from_mode(0o755)).unwrap();
    path
}

#[test]
fn a_frontend_crash_costs_one_file() {
    // Once as loose files, once through a database that also names a file
    // that does not exist.
    for with_database in [false, true] {
        let dir = project(if with_database { "crash-db" } else { "crash" }, BAD);
        if with_database {
            let entry = |f: &str| serde_json::json!({"directory": dir, "file": f, "arguments": ["cc", "-c", f]});
            let db = ["ok.c", "broken.c", "crash.c", "absent.c"].map(entry);
            std::fs::create_dir(dir.join("build")).unwrap();
            std::fs::write(
                dir.join("build/compile_commands.json"),
                serde_json::to_vec(&db).unwrap(),
            )
            .unwrap();
        }
        let frontend = crashing_frontend(&dir);
        let r = scan_json(&dir, Some(&frontend));
        assert_eq!(units(&r), ["broken.c", "ok.c"]);
        let failed: Vec<&str> = r
            .failed
            .iter()
            .map(|f| f.file.rsplit('/').next().unwrap())
            .collect();
        let want: &[&str] = if with_database {
            &["crash.c", "absent.c"]
        } else {
            &["crash.c"]
        };
        assert_eq!(failed, want);

        let o = scan(&dir, Some(&frontend), &[]);
        let text = String::from_utf8(o.stdout).unwrap();
        let line = |start: &str, name: &str| {
            text.lines()
                .find(|l| l.starts_with(start) && l.contains(name))
                .unwrap_or_else(|| panic!("no {start} {name} in {text}"))
        };
        assert!(line("not analysed: ", "crash.c").contains("the frontend crashed (signal: 11"));
        let broken = line("partial: ", "broken.c");
        assert!(broken.contains("nope") && broken.ends_with("(and 1 more errors)"));
        if with_database {
            assert!(line("not analysed: ", "absent.c").contains("absent.c"));
        }
    }
}

#[test]
fn where_a_database_is_found() {
    let dir = project(
        "places",
        &[
            ("top.c", ""),
            ("build.c", ""),
            ("own.c", ""),
            ("loose.c", ""),
        ],
    );
    let write = |place: &str, file: &str| {
        let place = dir.join(place);
        std::fs::create_dir_all(&place).unwrap();
        let db = serde_json::json!([{"directory": dir, "file": file, "command": format!("cc -c {file}")}]);
        std::fs::write(place.join("compile_commands.json"), db.to_string()).unwrap();
    };
    assert_eq!(units(&scan_json(&dir, None)).len(), 4);
    write(".fracture", "own.c");
    assert_eq!(units(&scan_json(&dir, None)), ["own.c"]);
    write("build", "build.c");
    assert_eq!(units(&scan_json(&dir, None)), ["build.c"]);
    write(".", "top.c");
    assert_eq!(units(&scan_json(&dir, None)), ["top.c"]);
    // One without C files is no use.
    write(".", "x.cpp");
    assert_eq!(units(&scan_json(&dir, None)), ["build.c"]);
}
