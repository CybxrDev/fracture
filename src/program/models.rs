//! Models: what library functions do, as data (ADR 0004).
//!
//! The shipped files in `models/` are embedded in the binary. Each file is a
//! list of `[[fn]]` entries; one entry can describe several functions and one
//! function can appear in several entries, which add up. A user file given
//! with `--model` replaces, field by field, what the shipped files say.

use super::ranges::Ranges;
use serde::{Deserialize, Deserializer};
use std::collections::{BTreeMap, BTreeSet};

const SHIPPED: &[(&str, &str)] = &[
    ("memory.toml", include_str!("../../models/memory.toml")),
    ("strings.toml", include_str!("../../models/strings.toml")),
    ("io.toml", include_str!("../../models/io.toml")),
    ("handles.toml", include_str!("../../models/handles.toml")),
    ("process.toml", include_str!("../../models/process.toml")),
    (
        "concurrency.toml",
        include_str!("../../models/concurrency.toml"),
    ),
    (
        "signal-safety.toml",
        include_str!("../../models/signal-safety.toml"),
    ),
];

/// Everything known about one library function. An absent field means
/// "not described", never "does not".
#[derive(Debug, Clone, Default, PartialEq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FnModel {
    /// Whether the returned pointer can be NULL, and why.
    pub returns_null: Option<NullKind>,
    /// The function returns its N-th argument (from 0) when it succeeds.
    pub returns_arg: Option<u32>,
    /// Return values that mean failure: integers or `[lo, hi]` pairs.
    #[serde(deserialize_with = "ranges")]
    pub failure: Ranges,
    /// Return values that mean success, where that is a small set.
    #[serde(deserialize_with = "ranges")]
    pub success: Ranges,
    /// Fails only if the system lacks something or refuses, whatever the input.
    pub scarce: bool,
    /// A failure value that only means that an argument is not supported.
    pub rejects: Option<Rejects>,
    /// Never returns NULL if this argument has this value, whatever
    /// `returns_null` says.
    pub always_found: Option<ArgIs>,
    /// The result is the length the whole text would have had, which can be
    /// more than was written.
    pub returns_wanted: Option<Wanted>,
    /// Gives up rights. If it fails, the process keeps them.
    pub drops: Option<Drops>,
    /// Returns which rights the process has.
    pub reports_rights: Option<Rights>,
    /// Pointer arguments that must not be NULL.
    pub nonnull: Vec<u32>,
    pub allocates: Vec<Allocates>,
    /// The memory it returns is all zero.
    pub clears: bool,
    pub frees: Vec<Frees>,
    /// Handles this function opens, needs open, or closes, beyond what
    /// `allocates` and `frees` say. An integer argument is the handle itself;
    /// a pointer argument points to it.
    pub handles: Vec<HandleOp>,
    pub noreturn: bool,
    /// Sends the signal in this argument to the caller itself.
    pub raises: Option<u32>,
    /// Atomically subtracts from the number this argument points to, and
    /// returns it.
    pub decrements: Option<u32>,
    /// `true`: on the POSIX async-signal-safe list. `false`: known not to be.
    pub signal_safe: Option<bool>,
    /// Why it is unsafe in a signal handler.
    pub signal_hazards: Vec<Hazard>,
    /// Saves the state in argument 0 for a later jump back, or jumps back.
    pub jump: Option<Jump>,
    /// Asks for a signal after the time in this argument; 0 cancels it.
    pub alarm: Option<u32>,
    /// Builds a set of signals.
    pub signal_set: Option<SetOp>,
    /// Changes which signals are blocked.
    pub signal_mask: Option<MaskOp>,
    /// Where untrusted data comes out.
    pub sources: Vec<Source>,
    /// Arguments that are dangerous when untrusted.
    pub sinks: Vec<Sink>,
    /// Data copied between arguments, e.g. `memcpy` from 1 to 0.
    pub flows: Vec<DataFlow>,
    /// Returns the length of the string in this argument.
    pub measures: Option<u32>,
    /// Arguments read up to a zero, however far away that is.
    pub strings: Vec<u32>,
    /// Buffers it writes without putting a zero behind what it writes.
    pub fills: Vec<Fills>,
    /// Sets memory to one value.
    pub wipes: Option<Wipes>,
    /// Looks for a byte within a limit.
    pub seeks: Option<Seeks>,
    pub locks: Vec<LockOp>,
    /// Initialises or destroys the lock this argument points to, so nobody
    /// else can be using it.
    pub sets_up_lock: Option<u32>,
    /// Reads or writes the object this argument points to atomically.
    pub atomic: Option<u32>,
    /// Waits for a thread to end.
    pub joins_thread: bool,
    /// Its callbacks run at most once, and nobody passes before they are done.
    pub once: bool,
    /// Functions handed over to be run later in another context.
    pub registers: Vec<Registers>,
    /// Function arguments called before this function returns.
    pub callbacks: Vec<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NullKind {
    Never,
    /// Only when memory runs out.
    Allocation,
    /// Only for extreme input, such as a time billions of years away.
    Extreme,
    /// On ordinary paths, but only after an allocation there has failed.
    #[serde(skip)]
    Failure,
    /// On ordinary paths: not found, end of input, bad argument.
    Ordinary,
}

/// A constant argument is taken for supported: the call would never work.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rejects {
    pub arg: u32,
    pub value: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArgIs {
    pub arg: u32,
    pub value: i64,
}

/// The arguments of a function like `read`, `memcpy` or `strncpy`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fills {
    pub to: u32,
    /// The number of bytes: the product of these arguments.
    pub size: Vec<u32>,
    /// Where the bytes come from; absent means from outside the program.
    pub from: Option<u32>,
    /// Stops at the zero of `from`, which is copied if it fits.
    #[serde(default)]
    pub text: bool,
}

/// The arguments of a function like `memset`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Wipes {
    pub arg: u32,
    pub size: u32,
    /// Absent means zero.
    pub value: Option<u32>,
}

/// The arguments of a function like `memchr` or `strnlen`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Seeks {
    pub arg: u32,
    /// The byte; absent means zero.
    pub byte: Option<u32>,
}

/// The arguments of a function like `snprintf` or `strlcpy`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Wanted {
    pub buffer: u32,
    pub size: u32,
    /// The format, directly followed by the values it prints.
    pub format: Option<u32>,
    /// The string that is copied.
    pub text: Option<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Drops {
    pub what: RightsKind,
    /// The id to go on with. 0 is the superuser's, and -1 changes nothing.
    pub id: Option<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rights {
    pub what: RightsKind,
    /// The real id: who started the process, whatever it was given since.
    #[serde(default)]
    pub real: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RightsKind {
    User,
    Group,
    /// The supplementary groups.
    Groups,
    /// Which part of the file system can be reached.
    Files,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Jump {
    Save,
    Back,
}

/// The function gives the caller ownership of a resource.
#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Allocates {
    /// `heap`, `file`, `fd`, `dir`, `mapping`, ... matched against [`Frees`].
    pub kind: String,
    /// Stored through this pointer argument; absent means returned.
    pub out: Option<u32>,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Frees {
    pub arg: u32,
    pub kind: String,
    /// Freed only if the call succeeds, like `realloc`.
    #[serde(default)]
    pub on_success_only: bool,
    /// Frees what the object holds, not the object itself, like `regfree`.
    #[serde(default)]
    pub contents: bool,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HandleOp {
    pub arg: u32,
    /// As in [`Allocates`].
    pub kind: String,
    pub op: HandleAction,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HandleAction {
    Open,
    /// Only works while it is open.
    Use,
    Close,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Hazard {
    /// Uses the malloc heap.
    Heap,
    /// Takes a lock the interrupted code may hold.
    Lock,
    /// Uses stdio buffers.
    Stdio,
    /// Uses other unprotected static state.
    State,
}

/// What a function does to the signal set its first argument points to, with
/// the signal its second argument names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SetOp {
    Empty,
    Fill,
    Add,
    Remove,
    /// Returns the set holding only the signal in the first argument, as an
    /// integer: what `sigaddset` expands to on macOS.
    Bit,
}

/// The arguments of a function like `sigprocmask`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MaskOp {
    /// Block, unblock or replace: three consecutive integers in that order,
    /// starting at 0 or 1 depending on the platform.
    pub how: u32,
    /// Pointer to the set to apply. NULL changes nothing.
    pub set: u32,
    /// Pointer that receives the mask in force before.
    pub old: u32,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    /// `network`, `file`, `environment` or `user`.
    pub kind: String,
    /// Written through this pointer argument; absent means returned.
    pub out: Option<u32>,
    /// `out` and every argument after it, as in `scanf`.
    #[serde(default)]
    pub rest: bool,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sink {
    pub arg: u32,
    pub role: SinkRole,
    /// For sizes: the buffer argument that must be at least that large.
    pub buffer: Option<u32>,
    /// For sizes: the argument from which exactly this many bytes are read.
    /// Equal to `buffer` if that is only read, as in `write`.
    pub reads: Option<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SinkRole {
    /// A number of bytes read from or written to a buffer.
    Size,
    /// A size to allocate.
    AllocSize,
    Format,
    /// Interpreted by a shell or executed.
    Command,
    Path,
    /// A string copied without any bound.
    UnboundedCopy,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DataFlow {
    pub from: u32,
    /// Written through this pointer argument; absent means returned.
    pub to: Option<u32>,
    /// `from` and every argument after it, as in `sprintf`.
    #[serde(default)]
    pub rest: bool,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockOp {
    pub arg: u32,
    pub op: LockAction,
    /// Several holders at once are possible, as for a read lock.
    #[serde(default)]
    pub shared: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LockAction {
    /// Held once the function returns.
    Acquire,
    /// Held only if it returns 0.
    TryAcquire,
    Release,
    /// Released and taken again inside the call, like `pthread_cond_wait`.
    Wait,
}

#[derive(Debug, Clone, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registers {
    pub context: ContextKind,
    /// The function, or a pointer to a structure holding it in `fields`.
    pub arg: u32,
    #[serde(default)]
    pub fields: Vec<String>,
    /// The argument the function will be given.
    pub data: Option<u32>,
    /// For signals: the argument holding the signal number.
    pub signal: Option<u32>,
}

/// The context a registered function later runs in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ContextKind {
    Signal,
    Thread,
    /// At process or thread exit, or around `fork`.
    Exit,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum RangeSpec {
    One(i64),
    Pair(i64, i64),
}

fn ranges<'de, D: Deserializer<'de>>(d: D) -> Result<Ranges, D::Error> {
    Ok(Ranges::new(
        Vec::<RangeSpec>::deserialize(d)?
            .into_iter()
            .map(|r| match r {
                RangeSpec::One(v) => (v, v),
                RangeSpec::Pair(lo, hi) => (lo, hi),
            }),
    ))
}

#[derive(Deserialize)]
struct Entry {
    names: Vec<String>,
    #[serde(flatten)]
    rest: toml::Table,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    #[serde(default, rename = "fn")]
    fns: Vec<Entry>,
}

/// All loaded models, by function name.
#[derive(Debug, Clone, Default)]
pub struct Models(BTreeMap<String, FnModel>);

impl Models {
    /// The models shipped with the engine.
    pub fn shipped() -> Models {
        let mut models = Models::default();
        for (name, text) in SHIPPED {
            for e in parse(text).unwrap_or_else(|e| panic!("models/{name}: {e}")) {
                for f in e.names {
                    models.0.entry(f).or_default().add(e.model.clone());
                }
            }
        }
        models
    }

    /// Applies a user model file: fields it sets replace the shipped ones.
    pub fn overlay(&mut self, text: &str) -> Result<(), String> {
        let mut file: BTreeMap<String, (FnModel, BTreeSet<String>)> = BTreeMap::new();
        for e in parse(text)? {
            for f in e.names {
                let (model, set) = file.entry(f).or_default();
                model.add(e.model.clone());
                set.extend(e.set.iter().cloned());
            }
        }
        for (f, (model, set)) in file {
            self.0.entry(f).or_default().replace(model, &set);
        }
        Ok(())
    }

    /// What is known about the library function `name`.
    pub fn get(&self, name: &str) -> Option<&FnModel> {
        self.0.get(name)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &FnModel)> {
        self.0.iter().map(|(n, m)| (n.as_str(), m))
    }
}

/// An entry, read.
struct Described {
    names: Vec<String>,
    model: FnModel,
    /// The fields it mentions.
    set: Vec<String>,
}

fn parse(text: &str) -> Result<Vec<Described>, String> {
    let file: File = toml::from_str(text).map_err(|e| e.to_string())?;
    let read = |e: Entry| {
        let set = e.rest.keys().cloned().collect();
        // Parsed on its own so that unknown keys are rejected.
        let model = FnModel::deserialize(toml::Value::Table(e.rest))
            .map_err(|err| format!("entry for {}: {err}", e.names.join(", ")))?;
        Ok(Described {
            names: e.names,
            model,
            set,
        })
    };
    file.fns.into_iter().map(read).collect()
}

/// Calls a macro with the kind and name of every field of [`FnModel`].
macro_rules! each_field {
    ($go:ident) => {
        $go!(option returns_null);
        $go!(option returns_arg);
        $go!(option rejects);
        $go!(option always_found);
        $go!(option returns_wanted);
        $go!(option drops);
        $go!(option reports_rights);
        $go!(option decrements);
        $go!(option measures);
        $go!(option wipes);
        $go!(option seeks);
        $go!(list strings);
        $go!(list fills);
        $go!(option sets_up_lock);
        $go!(option atomic);
        $go!(option raises);
        $go!(option signal_safe);
        $go!(option jump);
        $go!(option alarm);
        $go!(option signal_set);
        $go!(option signal_mask);
        $go!(list nonnull);
        $go!(list allocates);
        $go!(list frees);
        $go!(list handles);
        $go!(list signal_hazards);
        $go!(list sources);
        $go!(list sinks);
        $go!(list flows);
        $go!(list locks);
        $go!(list registers);
        $go!(list callbacks);
        $go!(flag noreturn);
        $go!(flag clears);
        $go!(flag scarce);
        $go!(flag joins_thread);
        $go!(flag once);
        $go!(ranges failure);
        $go!(ranges success);
    };
}

impl FnModel {
    /// Adds what another entry of the same source says.
    fn add(&mut self, b: FnModel) {
        macro_rules! add {
            (option $f:ident) => {
                if b.$f.is_some() {
                    self.$f = b.$f;
                }
            };
            (list $f:ident) => {
                self.$f.extend(b.$f)
            };
            (flag $f:ident) => {
                self.$f |= b.$f
            };
            (ranges $f:ident) => {
                self.$f = self.$f.union(&b.$f)
            };
        }
        each_field!(add);
    }

    /// Replaces the fields that are `set`, also by an empty list or `false`.
    fn replace(&mut self, b: FnModel, set: &BTreeSet<String>) {
        macro_rules! replace {
            ($kind:ident $f:ident) => {
                if set.contains(stringify!($f)) {
                    self.$f = b.$f;
                }
            };
        }
        each_field!(replace);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shipped_models_load_and_add_up() {
        let m = Models::shipped();
        let malloc = m.get("malloc").unwrap();
        assert_eq!(malloc.returns_null, Some(NullKind::Allocation));
        assert_eq!(malloc.signal_safe, Some(false));
        assert!(malloc.signal_hazards.contains(&Hazard::Heap));
        assert_eq!(malloc.allocates[0].kind, "heap");
        assert_eq!(m.get("write").unwrap().signal_safe, Some(true));
        assert!(m.get("open").unwrap().failure.contains(-1));
        assert_eq!(
            m.get("sigaction").unwrap().registers[0].context,
            ContextKind::Signal
        );
        // Entries for one function add up.
        let snprintf = m.get("snprintf").unwrap();
        assert_eq!(snprintf.returns_wanted.unwrap().size, 1);
        assert!(snprintf.failure.contains(-1));
        // The effective id is the second argument.
        assert_eq!(m.get("setreuid").unwrap().drops.unwrap().id, Some(1));
        assert!(m.get("getuid").unwrap().reports_rights.unwrap().real);
    }

    #[test]
    fn no_function_is_both_safe_and_hazardous() {
        for (name, m) in Models::shipped().iter() {
            assert!(
                m.signal_hazards.is_empty() || m.signal_safe == Some(false),
                "{name} has hazards but is not marked unsafe"
            );
        }
    }

    #[test]
    fn user_models_replace_fields_and_reject_typos() {
        let mut m = Models::shipped();
        m.overlay("[[fn]]\nnames = ['malloc', 'my_alloc']\nreturns_null = 'never'")
            .unwrap();
        assert_eq!(m.get("malloc").unwrap().returns_null, Some(NullKind::Never));
        assert_eq!(m.get("malloc").unwrap().allocates.len(), 1);
        assert_eq!(
            m.get("my_alloc").unwrap().returns_null,
            Some(NullKind::Never)
        );
        m.overlay(
            "[[fn]]\nnames = ['free', 'exit', 'read']\nfrees = []\nnoreturn = false\nfailure = []",
        )
        .unwrap();
        assert!(m.get("free").unwrap().frees.is_empty());
        assert!(!m.get("exit").unwrap().noreturn);
        let read = m.get("read").unwrap();
        assert!(!read.failure.contains(-1));
        // What the file does not mention stays.
        assert!(!read.sources.is_empty());
        let e = m
            .overlay("[[fn]]\nnames = ['x']\nretuns_null = 'never'")
            .unwrap_err();
        assert!(
            e.contains("retuns_null") && e.contains("entry for x"),
            "{e}"
        );
    }
}
