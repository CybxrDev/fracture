//! Fracture's engine: links FIR units into a program, lets each family
//! discover assumptions and guarantees in it, and reports the mismatches.
//!
//! Adding a family: see `docs/families.md`.

pub mod assist;
pub mod capture;
pub mod cli;
pub mod contract;
pub mod families;
pub mod frontend;
pub mod graph;
pub mod ir;
pub mod link;
pub mod program;
pub mod report;
pub mod scan;
#[doc(hidden)]
pub mod testkit;
pub mod verify;
