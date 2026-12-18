//! What a build linked: reading linker and archiver command lines, and which
//! source files end up in which program.

use crate::program::Recipe;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::path::{Component, Path, PathBuf};

pub const DATABASE: &str = "link_commands.json";

/// One link or archive command.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Link {
    pub directory: String,
    pub output: String,
    pub kind: LinkKind,
    /// Objects, archives and sources by path, and libraries as `-lname`.
    pub inputs: Vec<String>,
    /// Where the libraries are searched.
    #[serde(default)]
    pub dirs: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LinkKind {
    Program,
    /// A shared library or plugin.
    Library,
    /// Several objects linked into one.
    Object,
    /// Of an archive, a program only takes the members it needs.
    Archive,
}

/// Whether a program name is `ar`, `gcc-ar`, `llvm-ar-19` or the like.
pub fn is_archiver(name: &str) -> bool {
    let name = name.trim_end_matches(|c: char| c.is_ascii_digit() || matches!(c, '-' | '.'));
    name.rsplit('-').next() == Some("ar")
}

/// The archive an `ar` command adds to. `words` includes the program.
pub fn archive(directory: &str, words: &[String]) -> Option<Link> {
    let mut rest = words[1..].iter().filter(|w| !w.starts_with("--"));
    let operation = rest.next()?.trim_start_matches('-');
    if !operation.contains(['r', 'q']) || operation.contains(['d', 'x', 't', 'p']) {
        return None;
    }
    // The name of a member to insert next to.
    let skip = usize::from(operation.contains(['a', 'b', 'i']));
    let mut rest = rest.skip(skip);
    Some(Link {
        directory: directory.into(),
        output: rest.next()?.clone(),
        kind: LinkKind::Archive,
        inputs: rest.cloned().collect(),
        dirs: vec![],
    })
}

/// What a compiler driver or `ld` command that links produces.
/// `takes_value` lists the options whose value is the next word.
pub fn link(directory: &str, words: &[String], takes_value: &[&str]) -> Option<Link> {
    let mut out = Link {
        directory: directory.into(),
        output: "a.out".into(),
        kind: LinkKind::Program,
        inputs: vec![],
        dirs: vec![],
    };
    let mut i = 1;
    while i < words.len() {
        let w = words[i].as_str();
        let next = words.get(i + 1);
        i += if takes_value.contains(&w) { 2 } else { 1 };
        let value = |flag: &str| match w.strip_prefix(flag) {
            Some("") => next.cloned(),
            Some(v) => Some(v.to_string()),
            None => None,
        };
        match w {
            "-shared" | "-dynamiclib" | "-bundle" => out.kind = LinkKind::Library,
            "-r" | "-Wl,-r" => out.kind = LinkKind::Object,
            "-o" => out.output = next?.clone(),
            "-force_load" => out.inputs.extend(next.cloned()),
            "-filelist" => {
                let list = std::fs::read_to_string(Path::new(directory).join(next?)).ok()?;
                out.inputs.extend(list.lines().map(String::from));
            }
            _ if w.starts_with("-L") => out.dirs.extend(value("-L")),
            _ if w.starts_with("-l") => {
                out.inputs.extend(value("-l").map(|l| format!("-l{l}")));
            }
            _ if w.starts_with('-') => {}
            _ => out.inputs.push(w.into()),
        }
    }
    (!out.inputs.is_empty()).then_some(out)
}

/// Removes `.` and `..` without touching the file system.
pub fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// The object file a compile command writes.
pub fn object_of(directory: &Path, source: &Path, words: &[String]) -> PathBuf {
    let named = words.iter().enumerate().find_map(|(i, w)| {
        let v = w.strip_prefix("-o")?;
        if v.is_empty() {
            words.get(i + 1).cloned()
        } else {
            Some(v.to_string())
        }
    });
    let default = || Path::new(source.file_name().unwrap_or_default()).with_extension("o");
    normalize(&directory.join(named.map_or_else(default, PathBuf::from)))
}

/// Works out the programs of a build from its link commands. `objects` maps
/// object files to their sources.
pub fn recipes(links: &[Link], objects: &HashMap<PathBuf, PathBuf>) -> Vec<Recipe> {
    let mut made: HashMap<PathBuf, Vec<&Link>> = HashMap::new();
    let mut order = vec![];
    for l in links {
        let out = normalize(&Path::new(&l.directory).join(&l.output));
        let same = made.entry(out.clone()).or_insert_with(|| {
            order.push(out);
            vec![]
        });
        // An archive can be filled by several commands. Anything else is
        // replaced when it is linked again.
        if l.kind != LinkKind::Archive {
            same.clear();
        }
        same.push(l);
    }
    let build = Build {
        made,
        objects,
        sources: objects.values().map(PathBuf::as_path).collect(),
    };
    let mut used = HashSet::new();
    for l in build.made.values().flatten() {
        used.extend(l.inputs.iter().filter_map(|i| build.locate(l, i)));
    }
    let mut out = vec![];
    for path in order {
        let kind = build.made[&path][0].kind;
        let root = kind == LinkKind::Program || kind == LinkKind::Library && !used.contains(&path);
        if !root {
            continue;
        }
        let mut recipe = Recipe {
            name: path
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into(),
            ..Recipe::default()
        };
        build.add(&path, &mut recipe, &mut HashSet::new());
        // Programs `configure` tried out have no known sources.
        if !recipe.objects.is_empty() || !recipe.pools.is_empty() {
            out.push(recipe);
        }
    }
    out
}

struct Build<'a> {
    /// By output path.
    made: HashMap<PathBuf, Vec<&'a Link>>,
    objects: &'a HashMap<PathBuf, PathBuf>,
    sources: HashSet<&'a Path>,
}

impl Build<'_> {
    /// The path of an input. `None` for libraries from outside the build.
    fn locate(&self, l: &Link, input: &str) -> Option<PathBuf> {
        let below = |p: &str| normalize(&Path::new(&l.directory).join(p));
        let Some(name) = input.strip_prefix("-l") else {
            return Some(below(input));
        };
        l.dirs.iter().find_map(|d| {
            let files = ["so", "dylib", "a"].map(|e| below(d).join(format!("lib{name}.{e}")));
            let here = |f: &PathBuf| {
                self.made.contains_key(f) || !Path::new(d).is_absolute() && f.is_file()
            };
            files.into_iter().find(here)
        })
    }

    /// Adds everything that went into `path` to a program.
    fn add(&self, path: &Path, recipe: &mut Recipe, seen: &mut HashSet<PathBuf>) {
        let text = |p: &Path| p.to_string_lossy().into_owned();
        if !seen.insert(path.into()) {
            return;
        }
        let Some(links) = self.made.get(path) else {
            if let Some(source) = self.objects.get(path) {
                recipe.objects.push(text(source));
            } else if self.sources.contains(path) {
                recipe.objects.push(text(path));
            } else if matches!(
                path.extension().and_then(OsStr::to_str),
                Some("o" | "lo" | "a")
            ) {
                recipe.open = true;
            }
            return;
        };
        for l in links {
            let inputs = l.inputs.iter().filter_map(|i| self.locate(l, i));
            if l.kind == LinkKind::Archive {
                let mut members = Recipe::default();
                let mut inside = HashSet::new();
                inputs.for_each(|i| self.add(&i, &mut members, &mut inside));
                recipe.open |= members.open;
                recipe.pools.push(members.objects);
            } else {
                inputs.for_each(|i| self.add(&i, recipe, seen));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(line: &str) -> Vec<String> {
        line.split_whitespace().map(String::from).collect()
    }

    fn linked(line: &str) -> Link {
        link("/p", &words(line), &["-o", "-L", "-l", "-x"]).unwrap()
    }

    #[test]
    fn link_lines() {
        let l = linked("cc -g a.o b.c -L. -L lib -lu -l v x/libw.a -Wl,-z,now -o prog");
        assert_eq!(l.kind, LinkKind::Program);
        assert_eq!(l.output, "prog");
        assert_eq!(l.inputs, ["a.o", "b.c", "-lu", "-lv", "x/libw.a"]);
        assert_eq!(l.dirs, [".", "lib"]);
        assert_eq!(linked("cc -shared a.o").kind, LinkKind::Library);
        assert_eq!(linked("ld -r a.o -o b.o").kind, LinkKind::Object);
        assert!(link("/p", &words("cc --version"), &[]).is_none());
    }

    #[test]
    fn archive_lines() {
        let a = |line| archive("/p", &words(line)).map(|l| (l.output, l.inputs));
        let want = Some(("l.a".to_string(), words("a.o b.o")));
        for line in [
            "ar rv l.a a.o b.o",
            "ar -cq l.a a.o b.o",
            "ar rb x.o l.a a.o b.o",
        ] {
            assert_eq!(a(line), want, "{line}");
        }
        for line in ["ar t l.a", "ar x l.a a.o", "ar d l.a a.o", "ar --version"] {
            assert_eq!(a(line), None, "{line}");
        }
        for name in ["ar", "gcc-ar", "llvm-ar-19", "x86_64-linux-gnu-gcc-ar-13"] {
            assert!(is_archiver(name), "{name}");
        }
        for name in ["tar", "clang", "jar", "arch"] {
            assert!(!is_archiver(name), "{name}");
        }
    }

    #[test]
    fn programs_from_links() {
        let objects: HashMap<PathBuf, PathBuf> = ["a", "b", "u", "v", "w", "s"]
            .iter()
            .map(|n| (format!("/p/{n}.o").into(), format!("/p/{n}.c").into()))
            .collect();
        let ar = |line| archive("/p", &words(line)).unwrap();
        let links = [
            linked("cc conftest.c -o conftest"),
            ar("ar q libu.a u.o"),
            ar("ar q libu.a v.o"),
            linked("cc -shared s.o -o libs.so"),
            linked("ld -r w.o -o all.o"),
            linked("cc a.o all.o -L. -lu -lm -o one"),
            linked("cc b.c gone.o libs.so -o two"),
        ];
        let got = recipes(&links, &objects);
        let names: Vec<_> = got.iter().map(|r| r.name.as_str()).collect();
        assert_eq!(names, ["one", "two"]);
        assert_eq!(got[0].objects, ["/p/a.c", "/p/w.c"]);
        assert_eq!(got[0].pools, [["/p/u.c"], ["/p/v.c"]]);
        assert!(!got[0].open);
        assert_eq!(got[1].objects, ["/p/b.c", "/p/s.c"]);
        assert!(got[1].open);
    }

    #[test]
    fn where_objects_go() {
        let o = |line| object_of(Path::new("/p/x"), Path::new("/p/s/a.c"), &words(line));
        assert_eq!(o("cc -c ../s/a.c"), Path::new("/p/x/a.o"));
        assert_eq!(o("cc -c ../s/a.c -o ../b.o"), Path::new("/p/b.o"));
        assert_eq!(o("cc -c ../s/a.c -ob.lo"), Path::new("/p/x/b.lo"));
    }
}
