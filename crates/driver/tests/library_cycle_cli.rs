//! SAIL documents record the hash of each library they depend on, so the
//! libraries of a run that writes them must not import each other in a cycle.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/library_cycles")
}

fn driver(dir: &Path, args: &[String]) -> Output {
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--std-root")
        .arg(std_root)
        .arg("--color=never")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run driver")
}

fn libraries(case: &Path, names: &[&str]) -> Vec<String> {
    names
        .iter()
        .flat_map(|name| {
            [
                "--lib".to_owned(),
                format!("{name}={}", case.join(name).display()),
            ]
        })
        .collect()
}

fn written(dir: &Path) -> Vec<String> {
    let mut names = fs::read_dir(dir)
        .expect("read output directory")
        .map(|entry| {
            entry
                .expect("output entry")
                .file_name()
                .into_string()
                .unwrap()
        })
        .collect::<Vec<_>>();
    names.sort();
    names
}

#[test]
fn libraries_that_import_each_other_have_no_sail_documents() {
    for (case, names, message) in [
        (
            "two",
            &["la", "lb"][..],
            "libraries `la` and `lb` import each other in a cycle",
        ),
        (
            "three",
            &["la", "lb", "lc"],
            "libraries `la`, `lb` and `lc` import each other in a cycle",
        ),
    ] {
        let case_dir = fixtures().join(case);
        let mut args = libraries(&case_dir, names);
        args.push(case_dir.join("main.sol").display().to_string());

        for outputs in [
            &["--emit-sail", "-o", "."][..],
            &["--emit-sail", "-o", ".", "--emit-yul=out.yul", "--abi"],
        ] {
            let dir = tempfile::tempdir().expect("create temp dir");
            let run = [
                outputs.iter().map(|arg| (*arg).to_owned()).collect(),
                args.clone(),
            ]
            .concat();
            let output = driver(dir.path(), &run);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let label = format!("{case} {outputs:?}");
            assert_eq!(output.status.code(), Some(1), "{label}: {stderr}");
            assert!(stderr.contains("error[SC0127]"), "{label}: {stderr}");
            assert!(stderr.contains(message), "{label}: {stderr}");
            for (index, from) in names.iter().enumerate() {
                let to = names[(index + 1) % names.len()];
                assert!(
                    stderr.contains(&format!("`{from}` imports `{to}` here")),
                    "{label}: {stderr}"
                );
            }
            assert!(
                written(dir.path()).is_empty(),
                "{label}: wrote {:?}",
                written(dir.path())
            );
        }

        // Compiling without the documents accepts the cycle.
        let dir = tempfile::tempdir().expect("create temp dir");
        let run = [vec!["--emit-yul=out.yul".to_owned()], args].concat();
        let output = driver(dir.path(), &run);
        assert!(
            output.status.success(),
            "{case}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(written(dir.path()), ["out.yul"], "{case}");
    }
}

#[test]
fn modules_of_one_library_that_import_each_other_share_its_document() {
    let source = fixtures().join("modules");
    let documents = |root: &Path| {
        let dir = tempfile::tempdir().expect("create temp dir");
        let mut args = vec!["--emit-sail".to_owned(), "-o".to_owned(), ".".to_owned()];
        args.extend(libraries(root, &["lm"]));
        args.push(root.join("main.sol").display().to_string());
        let output = driver(dir.path(), &args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            written(dir.path()),
            ["lm.sail.json", "main.sail.json", "std.sail.json"]
        );
        let read = |name: &str| -> Value {
            serde_json::from_str(&fs::read_to_string(dir.path().join(name)).unwrap()).unwrap()
        };
        let (library, main) = (read("lm.sail.json"), read("main.sail.json"));
        let recorded = main["depends"]
            .as_array()
            .unwrap()
            .iter()
            .find(|dep| dep["library"] == "lm")
            .expect("main depends on lm")["hash"]
            .clone();
        assert_eq!(recorded, library["hash"]);
        (library["hash"].clone(), main["hash"].clone())
    };
    let (library, main) = documents(&source);

    // A changed body in the library changes its hash and main's.
    let changed = tempfile::tempdir().expect("create temp dir");
    fs::create_dir_all(changed.path().join("lm")).unwrap();
    fs::copy(source.join("main.sol"), changed.path().join("main.sol")).unwrap();
    fs::copy(source.join("lm/q.sol"), changed.path().join("lm/q.sol")).unwrap();
    let p = fs::read_to_string(source.join("lm/p.sol")).unwrap();
    assert_eq!(p.matches("return 5;").count(), 1);
    fs::write(
        changed.path().join("lm/p.sol"),
        p.replace("return 5;", "return 6;"),
    )
    .unwrap();
    let (changed_library, changed_main) = documents(changed.path());
    assert_ne!(changed_library, library);
    assert_ne!(changed_main, main);
}
