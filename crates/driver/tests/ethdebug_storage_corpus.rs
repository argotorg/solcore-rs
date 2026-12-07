//! `--ethdebug` changes no byte of the code, over the programs of the test
//! corpus.
//!
//! The debug output of a contract lists its storage fields with the slot each one
//! has. The compiler works the slots out only when debug output is asked for, by
//! folding the same size expressions that the code of the contract is generated
//! from. Plain compilation does none of that work, so comparing the two shows
//! whether the work reaches the code.
//!
//! Each program is compiled with `--bin` and with `--ethdebug`, both at
//! optimization level 0 (`try_compile` passes it), the only level that
//! `--ethdebug` allows. A program that plain compilation rejects (some fixtures
//! test a diagnostic) is left out. Every other program must also compile with
//! `--ethdebug`, and the bytecode files of the two runs must be the same. No
//! variable whose type is or contains a variant has a pointer in the output, and
//! no mapping field that holds one has a pointer template.
//!
//! The default run compares the programs of `FIXED`, which hold storage fields of
//! several kinds, loops, assembly, ABI coding, strings and reverts. The fixtures
//! of `tests/ethdebug` are compared by `ethdebug_conformance` and
//! `ethdebug_case_types`. The ignored test compares every program of `tests/e2e`
//! and `tests/ethdebug` (about 400 compilations, minutes of CPU time):
//!
//! ```text
//! cargo test -p solcore-driver --test ethdebug_storage_corpus --locked -- --ignored --nocapture
//! ```

use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "support/ethdebug_output.rs"]
mod ethdebug_output;

use ethdebug_output::{Output, for_each_in_parallel, repo_root, try_compile, variant_variables};

/// The programs of `tests/e2e` that the default run compares: storage fields,
/// loops, assembly, ABI coding, strings, closures and reverts.
const FIXED: [&str; 10] = [
    "mini-erc20",
    "struct-storage",
    "storage-array",
    "deposit",
    "forloops",
    "assembly",
    "abi-encode-types",
    "revert",
    "stringlit",
    "closure-parameters",
];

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

/// Compiles each program of `dirs` both ways and compares the two, as the module
/// documentation says. `with_fields_at_least` is how many of the programs that
/// compile must have a contract with storage fields, or the comparison says
/// little.
fn compare(mut dirs: Vec<PathBuf>, with_fields_at_least: usize) {
    dirs.sort();
    let programs = dirs.len();
    let rejected = AtomicUsize::new(0);
    let compared = AtomicUsize::new(0);
    let with_fields = AtomicUsize::new(0);
    let files = AtomicUsize::new(0);
    let at_most_two = AtomicUsize::new(0);
    let three_or_more = AtomicUsize::new(0);
    for_each_in_parallel(dirs, |dir| {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let Ok(plain) = try_compile(&dir, &["--bin"]) else {
            rejected.fetch_add(1, Ordering::Relaxed);
            return;
        };
        // A program that compiles without debug output compiles with it.
        let with_debug = try_compile(&dir, &["--ethdebug"])
            .unwrap_or_else(|stderr| panic!("{name}: --ethdebug failed: {stderr}"));
        compared.fetch_add(1, Ordering::Relaxed);
        if with_debug
            .contracts()
            .iter()
            .any(|contract| has_fields(&with_debug, contract))
        {
            with_fields.fetch_add(1, Ordering::Relaxed);
        }
        // No variable of a type that holds a variant has a pointer: where a
        // value of a variant type is stored is not part of its type.
        let variants = variant_variables(&with_debug);
        assert!(
            variants.with_pointer.is_empty(),
            "{name}: {:?}",
            variants.with_pointer
        );
        assert!(
            variants.with_template.is_empty(),
            "{name}: {:?}",
            variants.with_template
        );
        at_most_two.fetch_add(variants.at_most_two, Ordering::Relaxed);
        three_or_more.fetch_add(variants.three_or_more, Ordering::Relaxed);
        let names = bytecode_files(&plain);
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
    });
    let (rejected, compared) = (rejected.into_inner(), compared.into_inner());
    let with_fields = with_fields.into_inner();
    println!(
        "{programs} programs: {rejected} rejected by plain compilation, {compared} compiled \
         both ways ({with_fields} with storage fields, {} bytecode files compared)",
        files.into_inner()
    );
    println!(
        "{} variables listed with a variant of at most two cases and {} with one of three or more, none with a pointer",
        at_most_two.into_inner(),
        three_or_more.into_inner()
    );
    assert_eq!(rejected + compared, programs);
    // The programs must keep contracts with fields and most of them must
    // compile, or this checks little.
    assert!(
        with_fields >= with_fields_at_least,
        "only {with_fields} programs have fields"
    );
    assert!(
        compared * 10 >= programs * 8,
        "plain compilation rejected {rejected} of {programs} programs"
    );
}

#[test]
fn debug_output_changes_no_byte_of_the_fixed_programs() {
    let dirs: Vec<PathBuf> = FIXED
        .into_iter()
        .map(|name| repo_root().join("tests/e2e").join(name))
        .inspect(|dir| assert!(dir.join("main.sol").is_file(), "{}", dir.display()))
        .collect();
    compare(dirs, 4);
}

#[test]
#[ignore = "compiles the whole corpus twice; takes minutes"]
fn debug_output_changes_no_byte_of_any_program_that_compiles_without_it() {
    let dirs: Vec<PathBuf> = ["tests/e2e", "tests/ethdebug"]
        .into_iter()
        .flat_map(|corpus| fs::read_dir(repo_root().join(corpus)).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("main.sol").is_file())
        .collect();
    compare(dirs, 40);
}
