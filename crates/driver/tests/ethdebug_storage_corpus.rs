//! `--ethdebug` and the contracts of the end-to-end programs that have storage
//! fields.
//!
//! The debug output of such a contract lists its fields, with the slot each one
//! has, and the compiler works the slots out by folding the same size
//! expressions that the code of the contract is generated from. Producing them
//! must change no byte of the code.
//!
//! Every program of `tests/e2e` is compiled with `--ethdebug`. A program that
//! the driver rejects (some fixtures test a diagnostic) is left out. Of the
//! others, those with a contract that has a field are compiled again with
//! `--bin`, and the two sets of bytecode files must be the same. The programs of
//! `tests/ethdebug` are compared by the conformance test.

use std::{
    fs,
    path::PathBuf,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
};

#[path = "support/ethdebug_output.rs"]
mod ethdebug_output;

use ethdebug_output::{Output, repo_root, try_compile};

/// Whether a contract of `output` has a storage field: the runtime program lists
/// the fields in its program-level context.
fn has_fields(output: &Output, contract: &str) -> bool {
    let [_, (runtime, _)] = output.programs(contract);
    runtime["context"]["variables"]
        .as_array()
        .is_some_and(|variables| !variables.is_empty())
}

fn bytecode_files(output: &Output) -> Vec<String> {
    output
        .files()
        .into_iter()
        .filter(|file| file.ends_with(".bin") || file.ends_with(".bin-runtime"))
        .collect()
}

#[test]
fn debug_output_changes_no_byte_of_a_contract_that_has_storage_fields() {
    let mut dirs: Vec<PathBuf> = fs::read_dir(repo_root().join("tests/e2e"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("main.sol").is_file())
        .collect();
    dirs.sort();
    let programs = dirs.len();
    let queue = Mutex::new(dirs);
    let rejected = AtomicUsize::new(0);
    let with_fields = AtomicUsize::new(0);
    let contracts = AtomicUsize::new(0);
    let files = AtomicUsize::new(0);
    let workers = thread::available_parallelism().map_or(4, |n| n.get().min(8));
    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let next = queue.lock().unwrap().pop();
                    let Some(dir) = next else { break };
                    let name = dir.file_name().unwrap().to_string_lossy().into_owned();
                    let Ok(with_debug) = try_compile(&dir, &["--ethdebug"]) else {
                        rejected.fetch_add(1, Ordering::Relaxed);
                        continue;
                    };
                    let with_storage = with_debug
                        .contracts()
                        .into_iter()
                        .filter(|contract| has_fields(&with_debug, contract))
                        .count();
                    if with_storage == 0 {
                        continue;
                    }
                    with_fields.fetch_add(1, Ordering::Relaxed);
                    contracts.fetch_add(with_storage, Ordering::Relaxed);
                    let plain = try_compile(&dir, &["--bin"])
                        .unwrap_or_else(|stderr| panic!("{name}: --bin failed: {stderr}"));
                    let names = bytecode_files(&plain);
                    assert!(!names.is_empty(), "{name}: --bin wrote no bytecode");
                    assert_eq!(
                        names,
                        bytecode_files(&with_debug),
                        "{name}: the files differ"
                    );
                    for file in names {
                        assert_eq!(
                            plain.bytes(&file),
                            with_debug.bytes(&file),
                            "{name}: {file} differs with --ethdebug"
                        );
                        files.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let with_fields = with_fields.into_inner();
    println!(
        "{programs} programs: {} rejected by the driver, {with_fields} with storage fields \
         ({} contracts, {} bytecode files compared)",
        rejected.into_inner(),
        contracts.into_inner(),
        files.into_inner()
    );
    // The corpus must keep contracts with fields, or this checks nothing.
    assert!(with_fields >= 40, "only {with_fields} programs have fields");
}
