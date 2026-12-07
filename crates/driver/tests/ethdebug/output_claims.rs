//! Statements of the README section "Debug information" about the output of the
//! driver, each as a test over the programs of the ethdebug tests.

use std::{collections::BTreeSet, process::Command, sync::Mutex};

use crate::ethdebug_output;

use ethdebug_output::{cases, compile, compile_fresh, for_each_in_parallel, repo_root, std_root};

/// The compilation id as the README states it: `solcore-` and the keccak hash of
/// the compiler version, the optimization level and the path and text of each
/// source the compiler was given, each length-prefixed. The synthetic generated
/// sources are not given to the compiler, so they are left out.
fn id_of_the_inputs(compilation: &serde_json::Value) -> String {
    let mut data = Vec::new();
    let mut field = |text: &str| {
        data.extend((text.len() as u64).to_be_bytes());
        data.extend(text.as_bytes());
    };
    field(compilation["compiler"]["version"].as_str().unwrap());
    field("0");
    for source in compilation["sources"].as_array().unwrap() {
        let path = source["path"].as_str().unwrap();
        if !path.starts_with("solcore:generated/") {
            field(path);
            field(source["contents"].as_str().unwrap());
        }
    }
    let hash = hir::keccak::keccak256(&data);
    format!(
        "solcore-{}",
        hash.iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    )
}

/// "Debug information exists only for bytecode compiled with the Sonatina
/// backend; the Yul output carries none." The Yul text has no source annotation
/// and no mention of debug information, and it is the same text with and without
/// `--ethdebug`.
#[test]
fn the_yul_output_carries_no_debug_information() {
    // The Yul backend does not look at the program it translates for debug
    // information, so the default run takes the inline programs and the fixtures
    // that hold the most kinds of code: functions and lambdas, storage
    // helpers, and variants and enumerations. The ignored test below takes
    // every program.
    const DEFAULT: [&str; 3] = [
        "tests/ethdebug/calls",
        "tests/ethdebug/case-types",
        "tests/ethdebug/storage-custom",
    ];
    let chosen = cases()
        .into_iter()
        .filter(|case| case.temporary || DEFAULT.contains(&case.name.as_str()))
        .collect::<Vec<_>>();
    assert_eq!(
        chosen.len(),
        DEFAULT.len() + 3,
        "a program of the default run is missing"
    );
    check_yul_output(chosen);
}

/// The Yul output of every program of `tests/ethdebug` and of the inline
/// programs; run it after a change to the Yul backend or to what `--ethdebug`
/// writes:
///
/// ```text
/// cargo test -p solcore-driver --test ethdebug --locked -- --ignored every_program_has_yul_output
/// ```
#[test]
#[ignore = "compiles every program four times; takes a minute"]
fn every_program_has_yul_output_without_debug_information() {
    check_yul_output(cases());
}

fn check_yul_output(cases: Vec<ethdebug_output::Case>) {
    let yul = |case: &ethdebug_output::Case,
               object: &str,
               flags: &[&str],
               out: Option<&std::path::Path>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_solcore-driver"));
        command
            .current_dir(&case.dir)
            .arg("--emit-yul")
            .arg(format!("--emit-yul-object={object}"))
            .args(flags)
            .arg("--std-root")
            .arg(std_root());
        if let Some(out) = out {
            command.arg("-o").arg(out);
        }
        let result = command.arg("main.sol").output().expect("run driver");
        assert!(
            result.status.success(),
            "{}: {}",
            case.name,
            String::from_utf8_lossy(&result.stderr)
        );
        String::from_utf8(result.stdout).unwrap()
    };
    for_each_in_parallel(cases, |case| {
        // One contract of each program is enough: the others differ in the code
        // they translate, not in what the output may carry.
        for contract in compile(&case.dir, &["--ethdebug"])
            .contracts()
            .into_iter()
            .take(1)
        {
            let contract = if contract.ends_with("Deploy") {
                contract
            } else {
                format!("{contract}Deploy")
            };
            let plain = yul(&case, &contract, &[], None);
            assert!(plain.contains("object \""), "{}: no Yul object", case.name);
            for marker in ["@src", "@use-src", "@ast-id", "ethdebug", "sourceMap"] {
                assert!(
                    !plain.contains(marker),
                    "{} {contract}: the Yul output contains `{marker}`",
                    case.name
                );
            }
            let out = ethdebug_output::temp_dir("yul");
            let with_debug = yul(&case, &contract, &["--ethdebug"], Some(&out));
            let _ = std::fs::remove_dir_all(&out);
            assert_eq!(
                plain, with_debug,
                "{} {contract}: --ethdebug changes the Yul",
                case.name
            );
        }
    });
}

/// "Code that the compiler generated carries a `code` context pointing to a
/// synthetic compiler-generated source (`solcore:generated/<reason>`)." In the
/// emitted documents, no instruction carries a `remark`, every generated source
/// names one of the reasons the compiler has, and the entry code and storage
/// helpers occur.
#[test]
fn generated_code_points_to_a_synthetic_source() {
    let reasons = [
        "entry",
        "storage-helper",
        "derived",
        "literal",
        "function-choice",
    ];
    let seen = Mutex::new(BTreeSet::new());
    let programs = Mutex::new(Vec::new());
    for_each_in_parallel(cases(), |case| {
        programs.lock().unwrap().push(case.name.clone());
        let output = compile(&case.dir, &["--ethdebug"]);
        let compilation = output.compilation();
        // The id depends on the inputs alone, not on the generated sources.
        assert_eq!(
            compilation["id"],
            id_of_the_inputs(&compilation),
            "{}: compilation id",
            case.name
        );
        let generated_by_id: std::collections::BTreeMap<String, String> = compilation["sources"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|source| {
                let path = source["path"].as_str()?;
                let reason = path.strip_prefix("solcore:generated/")?;
                assert!(
                    reasons.contains(&reason),
                    "{}: the reason `{reason}` is not one the compiler has",
                    case.name
                );
                assert_eq!(
                    source["contents"].as_str().unwrap(),
                    format!("generated: {reason}"),
                    "{}: contents of `{path}`",
                    case.name
                );
                // The schema requires a language; the contents are a label, not Core
                // Solidity.
                assert_eq!(
                    source["language"], "text",
                    "{}: language of `{path}`",
                    case.name
                );
                Some((source["id"].as_str().unwrap().to_owned(), reason.to_owned()))
            })
            .collect();
        for contract in output.contracts() {
            for (program, _) in output.programs(&contract) {
                for instruction in program["instructions"].as_array().unwrap() {
                    let context = &instruction["context"];
                    assert!(
                        context.get("remark").is_none(),
                        "{}: unexpected remark: {instruction}",
                        case.name
                    );
                    let Some(source_id) = context["code"]["source"]["id"].as_str() else {
                        continue;
                    };
                    if let Some(reason) = generated_by_id.get(source_id) {
                        seen.lock().unwrap().insert(reason.clone());
                    }
                }
            }
        }
    });
    let (seen, programs) = (seen.into_inner().unwrap(), programs.into_inner().unwrap());
    // The storage helpers are the code of the fields of `storage-fields`.
    let mut required = vec!["entry"];
    if programs
        .iter()
        .any(|name| name == "tests/ethdebug/storage-fields")
    {
        required.push("storage-helper");
    }
    for reason in required {
        assert!(
            seen.contains(reason),
            "no instruction is `solcore:generated/{reason}`: {seen:?}"
        );
    }
}

/// The compilation id depends on the inputs of the compiler alone: the same
/// program compiled twice has the same id, which is the id of its real sources
/// without the synthetic generated sources that the output also lists.
#[test]
fn the_compilation_id_does_not_depend_on_the_generated_sources() {
    let case = cases()
        .into_iter()
        .find(|case| case.name == "inline cross-file")
        .unwrap();
    // The output of another run of the driver: `compile` would give the first
    // output twice.
    let first = compile(&case.dir, &["--ethdebug"]).compilation();
    let second = compile_fresh(&case.dir, &["--ethdebug"]).compilation();
    assert_eq!(first["id"], second["id"]);
    let sources = first["sources"].as_array().unwrap();
    let generated = sources
        .iter()
        .filter(|source| {
            source["path"]
                .as_str()
                .unwrap()
                .starts_with("solcore:generated/")
        })
        .count();
    assert!(generated > 0, "the program has generated code");
    assert_eq!(first["id"], id_of_the_inputs(&first));
}

/// "Each runtime instruction lists the contract's storage fields with their
/// types, except a field that a local of the same name hides." In `Hiding` a
/// field and a local are both `count`: before the local exists the field is
/// listed, afterwards only the local is, and every other field stays listed.
#[test]
fn a_field_that_a_local_of_the_same_name_hides_is_not_listed() {
    let dir = repo_root().join("tests/ethdebug/scopes");
    let text = std::fs::read_to_string(dir.join("main.sol")).unwrap();
    let output = compile(&dir, &["--ethdebug"]);
    let resources = output.resources();
    let main = output.source_id("main.sol");
    let [_, (runtime, _)] = output.programs("Hiding");

    let local_statement = text.find("let count").unwrap() as u64;
    let local = local_statement + 4;
    let local_end =
        local_statement + text[local_statement as usize..].find(';').unwrap() as u64 + 1;

    let (mut with_field, mut with_local) = (0, 0);
    for instruction in runtime["instructions"].as_array().unwrap() {
        let Some(variables) = instruction["context"]["variables"].as_array() else {
            continue;
        };
        let counts: Vec<_> = variables
            .iter()
            .filter(|variable| variable["identifier"] == "count")
            .collect();
        let [count] = counts[..] else {
            panic!("`count` is listed {} times: {instruction}", counts.len());
        };
        assert!(
            variables
                .iter()
                .any(|variable| variable["identifier"] == "other"),
            "the field `other` is hidden by nothing: {instruction}"
        );
        // A field is listed without a declaration (the program lists them
        // with one); a local has the declaration of its `let`.
        let is_local = match count.get("declaration") {
            None => {
                let template = count["pointer"]["template"]
                    .as_str()
                    .unwrap_or_else(|| panic!("expected template pointer: {instruction}"));
                assert_eq!(
                    resources["pointers"][template]["for"]["location"], "storage",
                    "{instruction}"
                );
                false
            }
            Some(declaration) => {
                assert_eq!(declaration["source"]["id"], main, "{instruction}");
                assert_eq!(declaration["range"]["offset"], local, "{instruction}");
                true
            }
        };
        // The instructions of the statements after the `let` list the local,
        // except those that list no local at all (a jump lists the fields only).
        let lists_locals = variables
            .iter()
            .any(|variable| variable.get("declaration").is_some());
        let code = &instruction["context"]["code"];
        if code["source"]["id"] == main && code["range"]["offset"].as_u64().unwrap() >= local_end {
            assert_eq!(is_local, lists_locals, "after the `let`: {instruction}");
        }
        if is_local {
            with_local += 1;
        } else {
            with_field += 1;
        }
    }
    println!("`count` is the field at {with_field} instructions and the local at {with_local}");
    assert!(with_field > 0, "the field is never listed");
    assert!(with_local > 0, "the local is never listed");
}
