//! The contract data model every family writes and every consumer reads.

use crate::ir::Loc;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Family {
    Nullness,
    ReturnDomain,
    SignalContext,
    Lifetime,
    TrustBoundary,
    SharedState,
    ObjectState,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Subject {
    /// What `func` returns.
    Return { func: String },
    Param {
        func: String,
        index: u32,
        name: String,
    },
    /// A variable or access path inside `func`.
    Object { func: String, path: String },
    /// A global, static, or record field shared between functions.
    Shared { path: String },
    /// The context `func` may be executed in.
    Context { func: String },
}

/// What is assumed or guaranteed, in a form that can be compared.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
pub enum Predicate {
    NonNull,
    MayBeNull,
    /// Values treated as (assumption) or used as (guarantee) failure.
    Values {
        ranges: Vec<(i64, i64)>,
    },
    AsyncSignalSafe,
    NotAsyncSignalSafe {
        calls: Vec<String>,
    },
    Live,
    Freed {
        by: String,
    },
    Bounded {
        by: Option<String>,
    },
    Untrusted {
        source: String,
    },
    HeldLock {
        lock: String,
    },
    NoLock,
    InState {
        state: String,
    },
    /// `established` of `total` call sites or accesses do this.
    Usual {
        what: String,
        established: u32,
        total: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Evidence {
    pub loc: Loc,
    pub func: String,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Assumption {
    pub id: String,
    pub family: Family,
    pub holder: String,
    pub subject: Subject,
    pub predicate: Predicate,
    /// One plain sentence.
    pub statement: String,
    pub loc: Loc,
    pub evidence: Vec<Evidence>,
    pub confidence: f64,
    /// Guarantees about the same subject, whether or not they suffice.
    pub guarantees: Vec<String>,
    pub status: Status,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Satisfied,
    Mismatched,
    /// Nothing known either way. Never turned into a finding.
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Guarantee {
    pub id: String,
    pub family: Family,
    pub provider: String,
    pub subject: Subject,
    pub predicate: Predicate,
    pub statement: String,
    /// Empty only when the provider is a library function described by a model.
    pub evidence: Vec<Evidence>,
    pub confidence: f64,
}

/// A named multiplier, kept so the final confidence can be explained.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Factor {
    pub name: String,
    pub value: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Classification {
    PotentialIssue,
    StrongCandidate,
    VerifiedVulnerability,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Finding {
    pub id: String,
    pub family: Family,
    pub title: String,
    pub assumption: String,
    /// Insufficient guarantees that contradict the assumption.
    pub guarantees: Vec<String>,
    /// Function that violates or fails to guarantee the assumption.
    pub violator: String,
    pub why: String,
    pub cwe: Option<u32>,
    /// Ordered steps joining both sides.
    pub path: Vec<Evidence>,
    pub factors: Vec<Factor>,
    pub confidence: f64,
    pub classification: Classification,
    /// Hash of the functions involved. A verification holds while it is the
    /// same.
    #[serde(default)]
    pub code: String,
    #[serde(default)]
    pub verification: Option<Verification>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Verification {
    pub tool: String,
    pub command: Vec<String>,
    /// The tool's own summary line.
    pub report: String,
    pub matched: Vec<String>,
}

impl Family {
    pub const ALL: [Family; 7] = [
        Family::Nullness,
        Family::ReturnDomain,
        Family::SignalContext,
        Family::Lifetime,
        Family::TrustBoundary,
        Family::SharedState,
        Family::ObjectState,
    ];

    /// The name used in JSON, on the command line and in fixtures.
    pub fn name(self) -> &'static str {
        match self {
            Family::Nullness => "nullness",
            Family::ReturnDomain => "return-domain",
            Family::SignalContext => "signal-context",
            Family::Lifetime => "lifetime",
            Family::TrustBoundary => "trust-boundary",
            Family::SharedState => "shared-state",
            Family::ObjectState => "object-state",
        }
    }
}

impl std::fmt::Display for Family {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl std::str::FromStr for Family {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        Family::ALL
            .into_iter()
            .find(|f| f.name() == s)
            .ok_or_else(|| {
                let names: Vec<_> = Family::ALL.iter().map(|f| f.name()).collect();
                format!("unknown family `{s}`; known: {}", names.join(", "))
            })
    }
}

impl Classification {
    /// What static analysis alone may claim at this confidence.
    pub fn of(confidence: f64) -> Classification {
        if confidence >= 0.7 {
            Classification::StrongCandidate
        } else {
            Classification::PotentialIssue
        }
    }
}

impl Evidence {
    pub fn new(loc: &Loc, func: &str, note: impl Into<String>) -> Evidence {
        Evidence {
            loc: loc.clone(),
            func: func.into(),
            note: note.into(),
        }
    }
}

/// Constructors leave `id` empty: `families::Store` assigns it.
impl Assumption {
    /// An assumption with status `Unknown` and full confidence.
    pub fn new(
        family: Family,
        holder: &str,
        subject: Subject,
        predicate: Predicate,
        statement: impl Into<String>,
        loc: &Loc,
    ) -> Assumption {
        Assumption {
            id: String::new(),
            family,
            holder: holder.into(),
            subject,
            predicate,
            statement: statement.into(),
            loc: loc.clone(),
            evidence: vec![],
            confidence: 1.0,
            guarantees: vec![],
            status: Status::Unknown,
        }
    }
}

impl Guarantee {
    pub fn new(
        family: Family,
        provider: &str,
        subject: Subject,
        predicate: Predicate,
        statement: impl Into<String>,
    ) -> Guarantee {
        Guarantee {
            id: String::new(),
            family,
            provider: provider.into(),
            subject,
            predicate,
            statement: statement.into(),
            evidence: vec![],
            confidence: 1.0,
        }
    }
}

impl Finding {
    /// A finding with no factors yet. `assumption` and `guarantees` are ids
    /// returned by the store.
    pub fn new(
        family: Family,
        assumption: &str,
        guarantees: Vec<String>,
        violator: &str,
        title: impl Into<String>,
        why: impl Into<String>,
    ) -> Finding {
        Finding {
            id: String::new(),
            family,
            title: title.into(),
            assumption: assumption.into(),
            guarantees,
            violator: violator.into(),
            why: why.into(),
            cwe: None,
            path: vec![],
            factors: vec![],
            confidence: 1.0,
            classification: Classification::of(1.0),
            code: String::new(),
            verification: None,
        }
    }

    /// Multiplies the confidence by a named factor and keeps the
    /// classification in step. Factors of 1 are recorded too: they explain.
    pub fn factor(&mut self, name: impl Into<String>, value: f64) {
        self.factors.push(Factor {
            name: name.into(),
            value,
        });
        self.confidence = self.factors.iter().map(|f| f.value).product();
        self.classification = Classification::of(self.confidence);
    }
}
