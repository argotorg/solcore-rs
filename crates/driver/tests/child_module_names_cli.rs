//! A contract, a trait or a data type is not named like a child module of its
//! module that the program loads, in any library: a name under the item's name
//! would name both a member of the item and an item of the module.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn driver(dir: &Path, args: &[String]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run driver")
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// The data type `D` of `@alice.util` and the module `@alice.util.D`, which the
/// entry loads, would both name `D`'s constructor and the module's function
/// under `alice:util.D`.
#[test]
fn a_library_type_named_like_a_child_module_the_program_loads_is_refused() {
    let sources = tempfile::tempdir().expect("create source dir");
    let library = sources.path().join("lib");
    write(
        &library.join("util.sol"),
        "pragma solcore;\n\nexport { D, one };\n\nenum D {\n    D(word)\n}\n\n\
         function one() returns (word) {\n    return 1;\n}\n",
    );
    write(
        &library.join("util/D.sol"),
        "pragma solcore;\n\nexport { h };\n\nfunction h() returns (word) {\n    return 44;\n}\n",
    );
    let entry = sources.path().join("main.sol");
    write(
        &entry,
        "pragma solcore;\n\nimport { one } from @alice.util;\nimport { h } from @alice.util.D;\n\n\
         contract Main {\n    function main() {\n        let x = one();\n        let y = h();\n\
         \x20       assembly {\n            sstore(0, x)\n            sstore(1, y)\n        }\n    }\n}\n",
    );
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let out = tempfile::tempdir().expect("create output dir");
    let output = driver(
        out.path(),
        &[
            "--std-root".to_owned(),
            std_root.display().to_string(),
            "--lib".to_owned(),
            format!("alice={}", library.display()),
            "--emit-sail".to_owned(),
            "-o".to_owned(),
            ".".to_owned(),
            entry.display().to_string(),
        ],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    for expected in [
        "error[SC0128]: type `D` is named like the module `@alice.util.D`, which the program loads",
        "util.sol:5:6",
        "the program loads `@alice.util.D` here",
    ] {
        assert!(stderr.contains(expected), "{expected}: {stderr}");
    }
    assert!(
        fs::read_dir(out.path()).unwrap().next().is_none(),
        "wrote documents: {stderr}"
    );
}
