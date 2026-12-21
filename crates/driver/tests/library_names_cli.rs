//! `std` and `main` name the standard library and the entry's own library, so
//! no library given with `--lib` takes either name; another std is given with
//! `--std-root`.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use serde_json::Value;

fn driver(dir: &Path, args: &[String]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run driver")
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

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

#[test]
fn a_library_named_std_or_main_is_refused_when_the_arguments_are_read() {
    let sources = tempfile::tempdir().expect("create source dir");
    let library = sources.path().join("lib");
    write(
        &library.join("opcodes.sol"),
        "pragma solcore;\nexport { add };\nfunction add(a: word, b: word) returns (word) {\n    return 42;\n}\n",
    );
    let entry = sources.path().join("main.sol");
    write(
        &entry,
        "pragma solcore;\nfunction main() returns (word) {\n    return 1;\n}\n",
    );
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");

    for (name, message) in [
        (
            "std",
            "a library given with `--lib` cannot be named `std`, the standard library's name; \
             use `--std-root PATH` to compile against another std",
        ),
        (
            "main",
            "a library given with `--lib` cannot be named `main`",
        ),
    ] {
        let value = format!("{name}={}", library.display());
        for form in [
            vec!["--lib".to_owned(), value.clone()],
            vec![format!("--lib={value}")],
            vec!["--external-lib".to_owned(), value.clone()],
            vec![format!("--external-lib={value}")],
        ] {
            for outputs in [
                &["--emit-yul=out.yul"][..],
                &["--emit-sail", "-o", "."],
                &["--emit-sail", "-o", ".", "--emit-yul=out.yul", "--abi"],
            ] {
                let dir = tempfile::tempdir().expect("create output dir");
                let mut args = vec!["--std-root".to_owned(), std_root.display().to_string()];
                args.extend(outputs.iter().map(|arg| (*arg).to_owned()));
                args.extend(form.iter().cloned());
                args.push(entry.display().to_string());
                let output = driver(dir.path(), &args);
                let stderr = String::from_utf8_lossy(&output.stderr);
                let label = format!("{form:?} {outputs:?}");
                assert_eq!(output.status.code(), Some(2), "{label}: {stderr}");
                assert!(stderr.contains(message), "{label}: {stderr}");
                assert!(
                    written(dir.path()).is_empty(),
                    "{label}: wrote {:?}",
                    written(dir.path())
                );
            }
        }
    }
}

/// Library names are compared up to case: two libraries whose names differ only
/// by case would write their documents to one file where file names ignore case.
#[test]
fn library_names_equal_up_to_case_are_refused_when_the_arguments_are_read() {
    let sources = tempfile::tempdir().expect("create source dir");
    let library = sources.path().join("lib");
    write(
        &library.join("util.sol"),
        "pragma solcore;\nexport { one };\nfunction one() returns (word) {\n    return 1;\n}\n",
    );
    let entry = sources.path().join("main.sol");
    write(
        &entry,
        "pragma solcore;\nimport { one } from @alice.util;\nimport { one as two } from @Alice.util;\n\
         function main() returns (word) {\n    return one() + two();\n}\n",
    );
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");

    for (names, message) in [
        (
            &["alice", "Alice"][..],
            "libraries `alice` and `Alice` given with `--lib` differ only by case: their documents \
             `alice.sail.json` and `Alice.sail.json` are one file where file names ignore case",
        ),
        (
            &["alice", "alice"],
            "library `alice` is given with `--lib` twice",
        ),
        (
            &["Std"],
            "a library given with `--lib` cannot be named `Std`, which differs only by case from \
             `std`",
        ),
        (
            &["MAIN"],
            "a library given with `--lib` cannot be named `MAIN`, which differs only by case from \
             `main`",
        ),
    ] {
        for form in ["--lib", "--external-lib"] {
            let dir = tempfile::tempdir().expect("create output dir");
            let mut args = vec![
                "--std-root".to_owned(),
                std_root.display().to_string(),
                "--emit-sail".to_owned(),
                "-o".to_owned(),
                ".".to_owned(),
            ];
            for name in names {
                args.push(format!("{form}={name}={}", library.display()));
            }
            args.push(entry.display().to_string());
            let output = driver(dir.path(), &args);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let label = format!("{names:?} {form}");
            assert_eq!(output.status.code(), Some(2), "{label}: {stderr}");
            assert!(stderr.contains(message), "{label}: {stderr}");
            assert!(
                written(dir.path()).is_empty(),
                "{label}: wrote {:?}",
                written(dir.path())
            );
        }
    }
}

#[test]
fn another_std_root_gives_other_documents() {
    let sources = tempfile::tempdir().expect("create source dir");
    let entry = sources.path().join("main.sol");
    write(
        &entry,
        "pragma solcore;\nimport { one } from std;\nfunction main() returns (word) {\n    return one();\n}\n",
    );
    let documents = |value: &str| {
        let std_root = sources.path().join(format!("std{value}"));
        write(
            &std_root.join("std.sol"),
            &format!(
                "pragma solcore;\nexport {{ one }};\nfunction one() returns (word) {{\n    return {value};\n}}\n"
            ),
        );
        let dir = tempfile::tempdir().expect("create output dir");
        let args = [
            "--std-root".to_owned(),
            std_root.display().to_string(),
            "--emit-sail".to_owned(),
            "-o".to_owned(),
            ".".to_owned(),
            entry.display().to_string(),
        ];
        let output = driver(dir.path(), &args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let read = |name: &str| -> Value {
            serde_json::from_str(&fs::read_to_string(dir.path().join(name)).unwrap()).unwrap()
        };
        let (std, main) = (read("std.sail.json"), read("main.sail.json"));
        assert_eq!(main["depends"][0]["library"], "std");
        assert_eq!(main["depends"][0]["hash"], std["hash"]);
        (std["hash"].clone(), main["hash"].clone())
    };
    let (std42, main42) = documents("42");
    let (std24, main24) = documents("24");
    assert_ne!(std42, std24);
    assert_ne!(main42, main24);
}
