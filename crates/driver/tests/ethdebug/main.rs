//! The tests of the debug information that `--ethdebug` writes, in one test
//! binary so that a program that several of them need is compiled once: the
//! driver compiles the programs of `tests/ethdebug` in seconds each, and the
//! tests would otherwise compile each of them many times (see
//! `ethdebug_output::compile`).
//!
//! Run one file of tests by its module name, for example
//! `cargo test -p solcore-driver --test ethdebug storage_corpus::`.

#[path = "../support/ethdebug_output.rs"]
mod ethdebug_output;
// The Released schema set is for the tests that compare it with the draft types.
#[allow(dead_code)]
#[path = "../support/ethdebug_schemas.rs"]
mod ethdebug_schemas;

mod call_stack;
mod case_types;
mod conformance;
mod output_claims;
mod stack_values;
mod storage_corpus;
mod storage_slots;
