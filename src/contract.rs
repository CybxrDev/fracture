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
    Param { func: String, index: u32, name: String },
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
    Values { ranges: Vec<(i64, i64)> },
    AsyncSignalSafe,
    NotAsyncSignalSafe { calls: Vec<String> },
    Live,
    Freed { by: String },
    Bounded { by: Option<String> },
    Untrusted { source: String },
    HeldLock { lock: String },
    NoLock,
    InState { state: String },
    /// `established` of `total` call sites or accesses do this.
    Usual { what: String, established: u32, total: u32 },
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
