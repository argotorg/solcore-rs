use std::{
    fs,
    path::Path,
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

#[test]
fn data_types_that_contain_themselves_are_refused_before_backend_emission() {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "solcore-recursive-layout-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");

    for source in [
        include_str!("../../hull/tests/fixtures/layouts/recursive_construction/main.sol"),
        include_str!("../../hull/tests/fixtures/layouts/recursive_field_match/main.sol"),
    ] {
        fs::write(&input, source).expect("write source");
        for backend in ["--emit-yul", "--emit-sonatina"] {
            let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
                .arg(&input)
                .arg(backend)
                .arg("--color=never")
                .output()
                .expect("run driver");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(1), "{backend}: {stderr}");
            assert!(stderr.contains("error[SC0261]"), "{backend}: {stderr}");
            assert!(
                stderr.contains("data type `Chain` contains itself"),
                "{backend}: {stderr}"
            );
            assert!(
                !stderr.contains("translation failed"),
                "{backend}: {stderr}"
            );
            assert!(
                output.stdout.is_empty(),
                "{backend}: emitted backend output"
            );
        }
    }

    fs::remove_dir_all(&dir).expect("remove temp dir");
}

/// The module that declares a data type which contains itself refuses it,
/// whether it is std under `--std-root` or a library given with `--lib`, and
/// whether the program uses the type or only imports it.
#[test]
fn data_types_that_contain_themselves_are_refused_in_std_and_libraries() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/recursive_data");
    let std_root = fixtures.join("std");
    let std_root = std_root.to_str().unwrap();
    let library = format!("chains={}", fixtures.join("chains").display());
    let library = library.as_str();
    for (entry, roots, declared) in [
        ("std_uses.sol", ["--std-root", std_root], "std.sol:5:16"),
        ("std_imports.sol", ["--std-root", std_root], "std.sol:5:16"),
        ("library_uses.sol", ["--lib", library], "chain.sol:5:16"),
        ("library_imports.sol", ["--lib", library], "chain.sol:5:16"),
    ] {
        let input = fixtures.join("main").join(entry);
        for outputs in [
            &["--emit-yul=out.yul"][..],
            &["--emit-sonatina=out.son"],
            &["--emit-hull=out.hull"],
            &["--emit-sail", "-o", "."],
            &["--emit-sail", "-o", ".", "--emit-yul=out.yul", "--abi"],
            &[],
        ] {
            let dir = tempfile::tempdir().expect("create temp dir");
            let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
                .args(roots)
                .args(outputs)
                .arg("--color=never")
                .arg(&input)
                .current_dir(dir.path())
                .output()
                .expect("run driver");
            let stderr = String::from_utf8_lossy(&output.stderr);
            let case = format!("{entry} {outputs:?}");
            assert_eq!(output.status.code(), Some(1), "{case}: {stderr}");
            assert_eq!(
                stderr.matches("error[SC0261]").count(),
                1,
                "{case}: {stderr}"
            );
            assert!(
                stderr.contains("data type `Chain` contains itself"),
                "{case}: {stderr}"
            );
            assert!(stderr.contains(declared), "{case}: {stderr}");
            assert!(output.stdout.is_empty(), "{case}: wrote to stdout");
            let written = fs::read_dir(dir.path())
                .expect("read temp dir")
                .map(|entry| entry.expect("temp dir entry").file_name())
                .collect::<Vec<_>>();
            assert!(written.is_empty(), "{case}: wrote {written:?}");
        }
    }
}
