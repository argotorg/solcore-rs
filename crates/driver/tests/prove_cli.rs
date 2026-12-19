use std::{
    collections::BTreeSet,
    fs::{self, File, FileTimes},
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, SystemTime},
};

use serde_json::Value;
use tempfile::TempDir;

const SOURCE: &str = include_str!("fixtures/prove/src/main.sol");
const MANIFEST: &str = include_str!("fixtures/prove/solcore.toml");
const PROOFS: &str = include_str!("fixtures/prove/proofs/Main.lean");
const LAKEFILE: &str = include_str!("fixtures/prove/proofs/lakefile.toml");
const LEAN_TOOLCHAIN: &str = include_str!("fixtures/prove/proofs/lean-toolchain");
const STD_ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../std");

#[test]
fn prove_refreshes_generated_files_without_rewriting_unchanged_files() {
    let project = project();
    let root = project.path();
    let proofs = root.join("proofs");
    let generated = proofs.join(".solcore");
    let sol = generated.join("Sol");
    let std_sol = generated.join("StdProofs/.solcore/SolStd");

    // Start in a subdirectory and use the driver's default std resolution.
    let output = run(prove(&proofs).arg("--no-build"));
    assert_success(&output);
    // The project's two files and every file of the copy, std's two included.
    assert_eq!(
        stderr(&output),
        format!(
            "solcore prove: {} files written\nsolcore prove: nothing was checked (--no-build)\n",
            2 + count_files(&generated.join("StdProofs"))
        )
    );
    assert_names(&generated, &["Sol", "StdProofs"]);
    assert_names(&sol, &["Main.lean", "main.sail.json"]);
    assert_names(&std_sol, &["Std.lean", "std.sail.json"]);
    let main = check_loader(&sol, "main", "Main", Some(("std", "SolStd.Std")));
    let std = check_loader(&std_sol, "std", "Std", None);
    assert_eq!(
        fs::read_to_string(sol.join("main.sail.json")).unwrap(),
        include_str!("fixtures/sail/128minierc20.sail.json"),
    );
    assert_eq!(
        fs::read_to_string(std_sol.join("std.sail.json")).unwrap(),
        include_str!("fixtures/sail/std.sail.json"),
    );

    let old_time = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    let files = [
        sol.join("Main.lean"),
        std_sol.join("Std.lean"),
        sol.join("main.sail.json"),
        std_sol.join("std.sail.json"),
    ];
    for file in &files {
        File::options()
            .write(true)
            .open(file)
            .unwrap()
            .set_times(FileTimes::new().set_modified(old_time))
            .unwrap();
    }
    fs::write(generated.join("stale.sail.json"), "old").unwrap();
    fs::write(sol.join("Stale.lean"), "old").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(&proofs, generated.join("stale-link")).unwrap();

    let output = run(prove(root).arg("--no-build"));
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 0 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    for file in &files {
        assert_eq!(fs::metadata(file).unwrap().modified().unwrap(), old_time);
    }
    assert_names(&generated, &["Sol", "StdProofs"]);
    assert_names(&sol, &["Main.lean", "main.sail.json"]);

    fs::write(
        root.join("src/main.sol"),
        SOURCE.replace("uint256(42)", "uint256(43)"),
    )
    .unwrap();
    let output = run(prove(root).args(["--no-build", "--std-root", STD_ROOT]));
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 2 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    assert_ne!(
        check_loader(&sol, "main", "Main", Some(("std", "SolStd.Std"))),
        main
    );
    assert_eq!(check_loader(&std_sol, "std", "Std", None), std);
    for file in [&files[1], &files[3]] {
        assert_eq!(fs::metadata(file).unwrap().modified().unwrap(), old_time);
    }
    assert_eq!(
        fs::read_to_string(proofs.join("Main.lean")).unwrap(),
        PROOFS
    );
    assert_eq!(
        fs::read_to_string(proofs.join("lakefile.toml")).unwrap(),
        LAKEFILE
    );
    assert_eq!(
        fs::read_to_string(proofs.join("lean-toolchain")).unwrap(),
        LEAN_TOOLCHAIN
    );
}

#[test]
fn prove_omits_the_dependency_import_when_the_document_has_none() {
    let project = project();
    let root = project.path();
    fs::write(
        root.join("src/main.sol"),
        "pragma solcore;\nfunction identity(x: word) returns (word) { return x; }\n",
    )
    .unwrap();

    assert_success(&run(prove(root).arg("--no-build")));
    let sol = root.join("proofs/.solcore/Sol");
    check_loader(&sol, "main", "Main", None);
    check_loader(
        &root.join("proofs/.solcore/StdProofs/.solcore/SolStd"),
        "std",
        "Std",
        None,
    );
}

#[test]
fn explicit_manifest_resolves_paths_and_prunes_unreachable_libraries() {
    let project = project();
    let root = project.path();
    fs::write(
        root.join("custom.toml"),
        "\
[package]
name = 'custom'
entry = 'src/entry.sol'
[libraries]
extra = 'libs/extra'
[prove]
dir = 'unused/../lean'
",
    )
    .unwrap();
    let entry = root.join("src/entry.sol");
    let source = "pragma solcore;\nfunction f() returns (word) { return 1; }\n";
    fs::write(
        &entry,
        "pragma solcore;\nimport { g } from @extra.util;\nfunction f() returns (word) { return g(); }\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("libs/extra")).unwrap();
    fs::write(root.join("libs/extra/unreachable.sol"), "invalid").unwrap();
    fs::write(
        root.join("libs/extra/util.sol"),
        "pragma solcore;\nexport { g };\nfunction g() returns (word) { return 1; }\n",
    )
    .unwrap();
    // The toolchain check reads the proof directory's lean-toolchain.
    let lean = root.join("lean");
    fs::create_dir(&lean).unwrap();
    fs::write(lean.join("lean-toolchain"), LEAN_TOOLCHAIN).unwrap();

    let invoke =
        || run(prove(&root.join("proofs")).args(["--manifest-path=../custom.toml", "--no-build"]));
    assert_success(&invoke());
    assert!(!root.join("proofs/.solcore").exists());
    assert!(!root.join("unused").exists());
    let sol = lean.join(".solcore/Sol");
    let std_sol = lean.join(".solcore/StdProofs/.solcore/SolStd");
    assert_names(
        &sol,
        &[
            "Extra.lean",
            "Main.lean",
            "extra.sail.json",
            "main.sail.json",
        ],
    );
    check_loader(&sol, "extra", "Extra", None);
    check_loader(&sol, "main", "Main", Some(("extra", "Sol.Extra")));
    let std = check_loader(&std_sol, "std", "Std", None);

    #[cfg(unix)]
    {
        // Both loaders belong to the project, even without any handwritten proofs.
        fs::write(lean.join("lakefile.toml"), LAKEFILE).unwrap();
        let lake = FakeLake::new(root);
        let output = run(lake
            .prove(root)
            .arg("--manifest-path=custom.toml")
            .env("CHECK_REPLY", "solcore-proofs-v1 2 0\n"));
        assert_success(&output);
        assert_eq!(
            lake.calls()[2],
            lake.check_call(".solcore/Sol/Extra.lean .solcore/Sol/Main.lean")
        );
        assert!(stderr(&output).ends_with("checked 0 theorems and replayed 2 project modules\n"));
    }

    fs::write(entry, source).unwrap();
    assert_success(&invoke());
    assert_names(&sol, &["Main.lean", "main.sail.json"]);
    assert_eq!(check_loader(&std_sol, "std", "Std", None), std);
}

#[test]
fn prove_rejects_a_document_with_two_dependencies_before_writing_files() {
    let project = project();
    let root = project.path();
    fs::write(
        root.join("solcore.toml"),
        format!("{MANIFEST}\n[libraries]\nextra = 'libs/extra'\n"),
    )
    .unwrap();
    fs::create_dir_all(root.join("libs/extra")).unwrap();
    fs::write(
        root.join("libs/extra/util.sol"),
        "pragma solcore;\nexport { g };\nfunction g() returns (word) { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/main.sol"),
        "\
pragma solcore;
import * from std;
import { g } from @extra.util;
function f() returns (uint256) { return uint256(g()); }
",
    )
    .unwrap();

    let output = run(prove(root).arg("--no-build"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(
        error.contains(
            "main.sail.json has 2 dependencies, but the Lean loader takes at most one dependency"
        ),
        "{error}"
    );
    assert!(!root.join("proofs/.solcore").exists());
}

#[test]
fn prove_refuses_libraries_that_import_each_other_before_writing_files() {
    let project = project();
    let root = project.path();
    let cycle = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/library_cycles/two");
    fs::write(
        root.join("solcore.toml"),
        format!("{MANIFEST}\n[libraries]\nla = 'libs/la'\nlb = 'libs/lb'\n"),
    )
    .unwrap();
    copy_sol_files(&cycle.join("la"), &root.join("libs/la"));
    copy_sol_files(&cycle.join("lb"), &root.join("libs/lb"));
    fs::copy(cycle.join("main.sol"), root.join("src/main.sol")).unwrap();

    let output = run(prove(root).arg("--no-build"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(error.contains("error[SC0127]"), "{error}");
    assert!(
        error.contains("libraries `la` and `lb` import each other in a cycle"),
        "{error}"
    );
    assert!(!root.join("proofs/.solcore").exists());
}

#[test]
fn prove_refuses_missing_or_invalid_manifests() {
    let empty = tempfile::tempdir().unwrap();
    let missing = run(prove(empty.path()).arg("--no-build"));
    assert_eq!(missing.status.code(), Some(1));
    assert!(stderr(&missing).contains("could not find solcore.toml"));

    let project = project();
    let root = project.path();
    for (config, diagnostic) in [
        ("typo = 'src/main.sol'", "unknown key `package.typo`"),
        ("[prove]\noutput = 'lean'", "unknown key `prove.output`"),
        ("[typo]", "unknown key `typo`"),
        (
            "[libraries]\nbad-name = 'libs/bad'",
            "library name `bad-name` does not give a Lean identifier",
        ),
        (
            "[libraries]\nfoo = 'libs/one'\nFoo = 'libs/two'",
            "libraries `foo` and `Foo` under `[libraries]` differ only by case",
        ),
        (
            "[libraries]\nalice = 'libs/one'\nALICE = 'libs/two'",
            "libraries `alice` and `ALICE` under `[libraries]` differ only by case",
        ),
        (
            "[libraries]\nMain = 'libs/one'",
            "a library under `[libraries]` cannot be named `Main`, which differs only by case \
             from `main`",
        ),
        (
            "[libraries]\nSTD = 'libs/one'",
            "a library under `[libraries]` cannot be named `STD`, which differs only by case \
             from `std`",
        ),
        (
            "[libraries]\nstd = 'libs/one'",
            "a library under `[libraries]` cannot be named `std`, the standard library's name; \
             use `--std-root PATH`",
        ),
        (
            "[libraries]\nmain = 'libs/one'",
            "a library under `[libraries]` cannot be named `main`",
        ),
    ] {
        fs::write(root.join("solcore.toml"), format!("{MANIFEST}\n{config}\n")).unwrap();
        let output = run(prove(root).arg("--no-build"));
        assert_eq!(output.status.code(), Some(1));
        assert!(stderr(&output).contains(diagnostic), "{}", stderr(&output));
        assert!(!root.join("proofs/.solcore").exists());
    }
}

#[test]
fn prove_preserves_the_existing_frontend_diagnostic_and_writes_nothing_on_error() {
    let project = project();
    let root = project.path();
    let entry = root.join("src/main.sol");
    fs::write(&entry, "pragma solcore;\nfunction broken(\n").unwrap();
    let proof = run(prove(root).arg("--no-build"));
    let compiler = run(cli(root).args(["--emit-sail", "src/main.sol"]));
    assert_eq!(proof.status.code(), Some(1));
    assert_eq!(proof.status, compiler.status);
    assert!(!proof.stderr.is_empty());
    assert_eq!(proof.stderr, compiler.stderr);
    assert!(!root.join("proofs/.solcore").exists());
}

#[test]
fn prove_reports_missing_lakefile_and_lake_after_generation() {
    let project = project();
    let root = project.path();
    let proofs = root.join("proofs");
    let bin = root.join("empty-bin");
    fs::create_dir(&bin).unwrap();

    fs::remove_file(proofs.join("lakefile.toml")).unwrap();
    let output = run(prove(root).env("PATH", &bin));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("no lakefile found"));
    check_loader(
        &proofs.join(".solcore/Sol"),
        "main",
        "Main",
        Some(("std", "SolStd.Std")),
    );

    fs::write(proofs.join("lakefile.toml"), LAKEFILE).unwrap();
    let output = run(prove(root).env("PATH", &bin));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("could not find `lake` on PATH"));
}

#[cfg(unix)]
#[test]
fn prove_runs_lake_in_the_proofs_directory_and_forwards_output_and_status() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    for code in [0, 37] {
        if code != 0 {
            fs::remove_file(root.join("proofs/lakefile.toml")).unwrap();
            fs::write(root.join("proofs/lakefile.lean"), "import Lake\n").unwrap();
        }
        let output = run(lake.prove(root).env("LAKE_CODE", code.to_string()));
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        assert_eq!(output.stdout, b"lake stdout\n");
        let std = std_copy_files(&root.join("proofs"));
        let last = if code == 0 {
            format!(
                "solcore prove: built 1 proof file, 1 generated loader and {} files of std's proofs\n\
                 solcore prove: checked 7 theorems and replayed 2 project modules\n",
                std.len()
            )
        } else {
            "solcore prove: every proof file is up to date, but `lake build` failed\n".to_owned()
        };
        assert!(
            stderr(&output).ends_with(&format!("lake stderr\n{last}")),
            "{}",
            stderr(&output)
        );
    }
}

#[cfg(unix)]
#[test]
fn prove_builds_every_proof_file_by_its_path() {
    let project = project();
    let root = project.path();
    let proofs = root.join("proofs");
    // Files no default target or import reaches, a lakefile and Lake's output.
    write_file(
        &proofs.join("Main/Extra.lean"),
        "theorem extra : True := trivial\n",
    );
    write_file(
        &proofs.join("Notes.lean"),
        "theorem notes : True := trivial\n",
    );
    write_file(
        &proofs.join("Deep/Er/X.lean"),
        "theorem x : True := trivial\n",
    );
    write_file(&proofs.join(".lake/build/Old.lean"), "built");
    write_file(&proofs.join("Deep/.lake/Old.lean"), "built");
    write_file(&proofs.join("Main/notes.txt"), "not Lean");
    fs::remove_file(proofs.join("lakefile.toml")).unwrap();
    fs::write(proofs.join("lakefile.lean"), "import Lake\n").unwrap();

    let lake = FakeLake::new(root);
    let output = run(&mut lake.prove(root));
    assert_success(&output);
    let std = std_copy_files(&proofs);
    assert!(std.contains(&".solcore/StdProofs/.solcore/SolStd/Std.lean".to_owned()));
    assert!(!std.iter().any(|file| file.ends_with("lakefile.lean")));
    let mut build = vec![
        "build",
        "@",
        "Deep/Er/X.lean",
        "Main/Extra.lean",
        "Main.lean",
        "Notes.lean",
        ".solcore/Sol/Main.lean",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect::<Vec<_>>();
    build.extend(std.iter().cloned());
    assert_eq!(
        lake.calls(),
        [
            "resolve-deps".to_owned(),
            build.join(" "),
            lake.check_call(
                "Deep/Er/X.lean Main/Extra.lean Main.lean Notes.lean .solcore/Sol/Main.lean"
            )
        ]
    );
    assert!(stderr(&output).ends_with(&format!(
        "solcore prove: built 4 proof files, 1 generated loader and {} files of std's proofs\n\
         solcore prove: checked 7 theorems and replayed 5 project modules\n",
        std.len()
    )));
}

#[cfg(unix)]
#[test]
fn prove_requires_the_project_check_after_a_successful_build() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let output = run(lake.prove(root).arg("--no-build"));
    assert_success(&output);
    assert!(!lake.log.exists());
    let check = lake.check_call("Main.lean .solcore/Sol/Main.lean");
    let script = fs::canonicalize(lake.checkout.join("scripts/check-project-proofs.lean")).unwrap();
    for (status, code, why) in [
        ("1", 1, "disallowed axiom"),
        ("2", 2, "usage"),
        ("37", 37, "kernel replay failed"),
        ("TERM", 128 + libc::SIGTERM, "interrupted"),
    ] {
        // A reply that looks successful cannot override the exit status.
        let output = run(lake
            .prove(root)
            .env("CHECK_CODE", status)
            .env("CHECK_ERROR", why));
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        assert_eq!(output.stdout, b"lake stdout\n");
        let error = stderr(&output);
        assert!(error.contains("solcore prove: built "), "{error}");
        let last = format!(
            "{why}\nsolcore-proofs-v1 2 7\n\
             solcore prove: project proof check failed (exit {code}, `{}`)\n",
            script.display()
        );
        assert!(error.ends_with(&last), "{error}");
        assert!(!error.contains("solcore prove: checked"), "{error}");
        let calls = lake.calls();
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[2], check);
    }
    for reply in [
        "",
        "solcore-proofs-v0 2 7",
        "solcore-proofs-v1 1 7",
        "solcore-proofs-v1 2 ?",
        "solcore-proofs-v1 2 7\nsolcore-proofs-v1 2 7",
    ] {
        let output = run(lake.prove(root).env("CHECK_REPLY", reply));
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(output.stdout, b"lake stdout\n");
        let error = stderr(&output);
        assert!(
            error.contains(&format!(
                "{reply}\nsolcore prove: missing or incompatible result"
            )),
            "{error}"
        );
        assert!(
            error.contains("Expected solcore-proofs-v1 for 2 modules"),
            "{error}"
        );
        assert!(!error.contains("solcore prove: checked"), "{error}");
        let calls = lake.calls();
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[2], check);
    }
    fs::remove_file(&script).unwrap();
    let output = run(lake.prove(root).arg("--allow-unpinned-solcore-lean"));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).ends_with(&format!(
        "solcore prove: missing checker `{}`. Use a solcore-lean revision with the \
         v1 project proof checker (std's proofs name commit {})\n",
        script.display(),
        lake.commit
    )));
    assert!(!stderr(&output).contains("solcore prove: checked"));
    assert_eq!(lake.calls().len(), 2);
}

#[cfg(unix)]
#[test]
fn prove_fails_if_lake_cannot_start_the_checker() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    // Only the stub is on PATH, so git is unavailable too.
    let output = run(lake
        .prove(root)
        .arg("--allow-unpinned-solcore-lean")
        .env("PATH", &lake.bin)
        .env("LAKE_REMOVE_AFTER_BUILD", "1"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(error.contains("solcore prove: built "), "{error}");
    assert!(
        error.ends_with("could not find `lake` on PATH\n"),
        "{error}"
    );
    assert!(!error.contains("solcore prove: checked"), "{error}");
    assert_eq!(lake.calls().len(), 2);
}

#[cfg(unix)]
#[test]
fn prove_uses_the_manifest_checker_and_preserves_paths_with_spaces() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    write_file(&root.join("proofs/Main/With space.lean"), "import Main\n");
    let checkout = root.join("resolved checkout");
    write_file(
        &checkout.join("scripts/check-project-proofs.lean"),
        "-- checker\n",
    );
    let checkout = fs::canonicalize(checkout).unwrap();
    let manifest = serde_json::json!({
        "packagesDir": ".lake/packages",
        "packages": [{"name": "«solcore-lean»", "type": "path", "dir": "../resolved checkout"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    let output = run(lake
        .prove(root)
        .env_remove("SOLCORE_LEAN")
        .arg("--allow-unpinned-solcore-lean"));
    assert_success(&output);
    let calls = lake.calls();
    assert_eq!(
        calls[2],
        format!(
            "env lean -j1 --run {}/scripts/check-project-proofs.lean v1 \
             Main/With space.lean Main.lean .solcore/Sol/Main.lean",
            checkout.display()
        )
    );
    assert!(stderr(&output).ends_with(
        "checked 7 theorems and replayed 3 project modules against an unpinned solcore-lean\n"
    ));
    let output = run(lake
        .prove(root)
        .env_remove("SOLCORE_LEAN")
        .arg("--allow-unpinned-solcore-lean")
        .env("CHECK_CODE", "1")
        .env("CHECK_ERROR", "disallowed axiom sorryAx"));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("disallowed axiom sorryAx"));
    assert!(!stderr(&output).contains("solcore prove: checked"));
    assert_eq!(lake.calls(), calls);
}

#[cfg(unix)]
#[test]
fn prove_names_each_file_lake_did_not_check() {
    let project = project();
    let root = project.path();
    let proofs = root.join("proofs");
    // An ill-typed theorem in a file that nothing imports: Lake builds it, and it fails.
    write_file(
        &proofs.join("Unimported.lean"),
        "theorem wrong : 1 = 2 := rfl\n",
    );
    let lake = FakeLake::new(root);
    let output = run(lake
        .prove(root)
        .env("LAKE_CODE", "1")
        .env("LAKE_STALE", "Unimported.lean"));
    assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
    let error = stderr(&output);
    assert!(
        error.ends_with("lake stderr\nsolcore prove: not checked: Unimported.lean\n"),
        "{error}"
    );
    // The proofs are asked about together, then one by one; the loaders and std's proofs are
    // checked together.
    let calls = lake.calls();
    assert_eq!(
        calls[..2],
        [
            "resolve-deps".to_owned(),
            format!(
                "build @ Main.lean Unimported.lean .solcore/Sol/Main.lean {}",
                std_copy_files(&proofs).join(" ")
            )
        ]
    );
    let probes = calls[2..]
        .iter()
        .map(|call| call.strip_prefix("build --no-build --quiet ").unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        probes[..4],
        [
            "Main.lean Unimported.lean",
            "Main.lean",
            "Unimported.lean",
            ".solcore/Sol/Main.lean",
        ]
    );
    assert_eq!(probes[4], std_copy_files(&proofs).join(" "));
    assert_eq!(probes.len(), 5);

    // A lakefile whose libraries leave the proofs out: Lake refuses them as targets.
    let std = std_copy_files(&proofs);
    let output = run(lake
        .prove(root)
        .env("LAKE_CODE", "1")
        .env("LAKE_UNKNOWN", "Main.lean Unimported.lean")
        .env("LAKE_STALE", format!(".solcore/Sol/Main.lean {}", std[0])));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    for line in [
        "solcore prove: not checked: Main.lean (Lake: unknown target `Main.lean`)\n",
        "solcore prove: not checked: Unimported.lean (Lake: unknown target `Unimported.lean`)\n",
        "solcore prove: not checked: .solcore/Sol/Main.lean\n",
        "solcore prove: not checked: std's proofs in .solcore/StdProofs\n",
        "must be a module of one of the lakefile's libraries",
    ] {
        assert!(error.contains(line), "{line}\n{error}");
    }
    assert!(!error.contains("solcore prove: checked"), "{error}");
}

#[cfg(unix)]
#[test]
fn prove_stops_before_the_build_if_lake_cannot_resolve_dependencies() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let output = run(lake.prove(root).env_remove("SOLCORE_LEAN"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(error.contains("set SOLCORE_LEAN"), "{error}");
    assert!(error.contains("`lake resolve-deps` in"), "{error}");
    assert_eq!(lake.calls(), ["resolve-deps"]);
}

#[cfg(unix)]
#[test]
fn prove_accepts_the_bare_solcore_lean_name_and_a_relative_path() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let manifest = serde_json::json!({
        "packages": [{"name": "solcore-lean", "type": "path", "dir": "../solcore-lean"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    assert_success(&run(&mut lake.prove(root)));
}

#[cfg(unix)]
#[test]
fn prove_finds_the_git_checkout_in_lakes_packages_directory() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let proofs = root.join("proofs");
    for (packages, input_rev) in [
        (".lake/packages", None),
        (".lake/other packages", Some("main")),
    ] {
        let checkout = proofs.join(packages).join("solcore-lean");
        fs::create_dir_all(checkout.parent().unwrap()).unwrap();
        fs::rename(&lake.checkout, &checkout).unwrap();
        let manifest = serde_json::json!({
            "version": "1.2.0",
            "packagesDir": packages,
            "packages": [{
                "name": "«solcore-lean»", "scope": "", "type": "git", "inherited": false,
                "url": "https://example.invalid/solcore-lean", "rev": lake.commit,
                "inputRev": input_rev, "subDir": null, "configFile": "lakefile.lean",
                "manifestFile": "lake-manifest.json"
            }]
        });
        fs::write(proofs.join("lake-manifest.json"), manifest.to_string()).unwrap();
        let output = run(&mut lake.prove(root));
        assert_success(&output);
        assert!(stderr(&output).contains(&format!(
            "solcore prove: solcore-lean {} at {}\n",
            lake.commit,
            fs::canonicalize(&checkout).unwrap().display()
        )));
        fs::rename(&checkout, &lake.checkout).unwrap();
    }
}

#[cfg(unix)]
#[test]
fn prove_checks_the_solcore_lean_commit_std_proofs_name() {
    const FLAG: &str = "--allow-unpinned-solcore-lean";
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let proofs = fs::canonicalize(root.join("proofs")).unwrap();
    let manifest = proofs.join("lake-manifest.json");
    let checkout = fs::canonicalize(&lake.checkout).unwrap();
    let shown = checkout.display();
    let pin = &lake.commit;
    let pin_file = proofs.join(".solcore/StdProofs/solcore-lean.commit");
    let assert_parts = |output: &Output, code: i32, parts: &[String]| {
        let error = stderr(output);
        assert_eq!(output.status.code(), Some(code), "{error}");
        for part in parts {
            assert!(error.contains(part.as_str()), "{part}\n{error}");
        }
    };
    let unpinned = format!(
        "solcore prove: using an unpinned solcore-lean ({FLAG}): std's proofs name {pin}\n"
    );

    // The clean checkout at the commit std's proofs name.
    let output = run(&mut lake.prove(root));
    assert_parts(
        &output,
        0,
        &[format!("solcore prove: solcore-lean {pin} at {shown}\n")],
    );
    assert!(!stderr(&output).contains("unpinned"));
    assert_eq!(lake.calls()[0], "resolve-deps");

    // Another commit: refused before any build, unless the flag is given.
    fs::write(lake.checkout.join("Solcore.lean"), "-- changed\n").unwrap();
    git(&lake.checkout, &["commit", "-qam", "another"]);
    let other = git(&lake.checkout, &["rev-parse", "HEAD"]);
    let output = run(&mut lake.prove(root));
    assert_parts(
        &output,
        1,
        &[
            format!("solcore prove: solcore-lean {other} at {shown}\n"),
            format!(
                "solcore-lean at `{shown}` is at commit {other}, but std's proofs were written for commit {pin} (`{}`): check out {pin} there\n",
                pin_file.display()
            ),
            format!("to check the proofs against this checkout all the same, pass {FLAG}\n"),
        ],
    );
    assert_eq!(lake.calls(), ["resolve-deps"]);
    let output = run(lake.prove(root).arg(FLAG));
    assert_parts(&output, 0, std::slice::from_ref(&unpinned));
    assert!(stderr(&output).ends_with(" against an unpinned solcore-lean\n"));

    // Changes over the commit: to a tracked file, and an untracked one.
    git(&lake.checkout, &["checkout", "-q", pin]);
    fs::write(lake.checkout.join("Solcore.lean"), "-- edited\n").unwrap();
    let output = run(&mut lake.prove(root));
    assert_parts(
        &output,
        1,
        &[format!(
            "solcore-lean at `{shown}` has changes over its commit: commit or remove them\n   M Solcore.lean\n"
        )],
    );
    git(&lake.checkout, &["checkout", "-q", "--", "Solcore.lean"]);
    fs::write(lake.checkout.join("Extra.lean"), "-- new\n").unwrap();
    let output = run(&mut lake.prove(root));
    assert_parts(&output, 1, &["\n  ?? Extra.lean\n".to_owned()]);
    fs::remove_file(lake.checkout.join("Extra.lean")).unwrap();
    assert_success(&run(&mut lake.prove(root)));

    // `SOLCORE_LEAN` names another directory, but the manifest keeps the checkout.
    let plain = root.join("plain");
    write_file(&plain.join("Solcore.lean"), "-- no git\n");
    write_file(
        &plain.join("scripts/check-project-proofs.lean"),
        "-- checker\n",
    );
    let plain = fs::canonicalize(&plain).unwrap();
    let stale = format!(
        "`{}` names solcore-lean at `{shown}`, but `SOLCORE_LEAN` names `{}`: Lake keeps the manifest's path, so remove `{}` and run `lake build -R` once in `{}`",
        manifest.display(),
        plain.display(),
        manifest.display(),
        proofs.display()
    );
    for flag in [None, Some(FLAG)] {
        let output = run(lake.prove(root).env("SOLCORE_LEAN", &plain).args(flag));
        assert_parts(&output, 1, std::slice::from_ref(&stale));
        assert_eq!(lake.calls(), ["resolve-deps"]);
    }

    // A directory without git metadata of its own.
    fs::remove_file(&manifest).unwrap();
    let output = run(lake.prove(root).env("SOLCORE_LEAN", &plain));
    assert_parts(
        &output,
        1,
        &[
            format!(
                "solcore prove: solcore-lean of unknown commit at {}\n",
                plain.display()
            ),
            format!(
                "the commit of solcore-lean at `{}` cannot be determined: it is not the top of a git checkout; use a git checkout of solcore-lean at {pin}\n",
                plain.display()
            ),
        ],
    );
    let output = run(lake.prove(root).env("SOLCORE_LEAN", &plain).arg(FLAG));
    assert_parts(&output, 0, &[unpinned]);
}

#[cfg(unix)]
#[test]
fn prove_checks_std_proofs_in_std_package() {
    let dir = tempfile::tempdir().unwrap();
    let std = dir.path().join("std");
    copy_sol_files(Path::new(STD_ROOT), &std);
    fs::write(
        std.join("solcore.toml"),
        "[package]\nname = 'std'\nlibrary = 'std'\n",
    )
    .unwrap();
    let proofs = std.join("proofs");
    write_file(&proofs.join("lakefile.lean"), "import Lake\n");
    write_file(&proofs.join("StdProofs.lean"), "import StdProofs.Law\n");
    write_file(
        &proofs.join("StdProofs/Law.lean"),
        "theorem law : True := trivial\n",
    );
    let lake = FakeLake::new(dir.path());
    write_file(
        &proofs.join("solcore-lean.commit"),
        &format!("{}\n", lake.commit),
    );
    assert_success(&run(lake.prove_std(&proofs).arg("--no-build")));
    assert!(!lake.log.exists());
    let output = run(&mut lake.prove_std(&proofs));
    assert_success(&output);
    assert_eq!(
        lake.calls(),
        [
            "resolve-deps".to_owned(),
            "build @ StdProofs/Law.lean StdProofs.lean .solcore/SolStd/Std.lean".to_owned(),
            lake.check_call("StdProofs/Law.lean StdProofs.lean .solcore/SolStd/Std.lean")
        ]
    );
    assert!(stderr(&output).contains(&format!(
        "solcore prove: solcore-lean {} at {}\n",
        lake.commit,
        fs::canonicalize(&lake.checkout).unwrap().display()
    )));
    assert!(
        stderr(&output).ends_with(
            "solcore prove: built 2 proof files and 1 generated loader\n\
             solcore prove: checked 7 theorems and replayed 3 project modules\n"
        ),
        "{}",
        stderr(&output)
    );
}

#[test]
fn prove_copies_std_proofs_into_a_project_and_checks_its_toolchain() {
    // A std root whose proofs hold files to copy and each entry the copy leaves out.
    let dir = tempfile::tempdir().unwrap();
    let std = dir.path().join("std");
    copy_sol_files(Path::new(STD_ROOT), &std);
    let source = std.join("proofs");
    let copied = [
        ("lean-toolchain", LEAN_TOOLCHAIN),
        ("lakefile.lean", "import Lake\n"),
        ("StdProofs.lean", "import StdProofs.Law\n"),
        ("StdProofs/Law.lean", "theorem law : True := trivial\n"),
    ];
    let left_out = [
        (".lake/build/trace", "built"),
        (".solcore/SolStd/Std.lean", "stale"),
        ("lake-manifest.json", "{}"),
    ];
    for (file, text) in copied.iter().chain(&left_out) {
        write_file(&source.join(file), text);
    }

    let project = project();
    let root = project.path();
    let proofs = root.join("proofs");
    let copy = proofs.join(".solcore").join("StdProofs");
    let invoke = || run(prove(root).arg("--no-build").arg("--std-root").arg(&std));

    let output = invoke();
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 8 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    // The project has no std loader of its own: `import SolStd.Std` is the copy's.
    assert_names(&proofs.join(".solcore"), &["Sol", "StdProofs"]);
    assert_names(
        &proofs.join(".solcore/Sol"),
        &["Main.lean", "main.sail.json"],
    );
    check_loader(
        &proofs.join(".solcore/Sol"),
        "main",
        "Main",
        Some(("std", "SolStd.Std")),
    );
    assert_names(
        &copy,
        &[
            ".solcore",
            "StdProofs",
            "StdProofs.lean",
            "lakefile.lean",
            "lean-toolchain",
        ],
    );
    for (file, text) in copied {
        assert_eq!(fs::read_to_string(copy.join(file)).unwrap(), text, "{file}");
    }
    let std_sol = copy.join(".solcore/SolStd");
    assert_names(&copy.join(".solcore"), &["SolStd"]);
    assert_names(&std_sol, &["Std.lean", "std.sail.json"]);
    check_loader(&std_sol, "std", "Std", None);
    let read_json =
        |path: PathBuf| -> Value { serde_json::from_slice(&fs::read(path).unwrap()).unwrap() };
    assert_eq!(
        read_json(proofs.join(".solcore/Sol/main.sail.json"))["depends"][0]["hash"],
        read_json(std_sol.join("std.sail.json"))["hash"],
    );

    let output = invoke();
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 0 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );

    // The copy's build stays; a file that is not in std's proofs leaves, and so does a loader
    // under the root `Sol`, which is the project's.
    write_file(&copy.join(".lake/build/trace"), "the copy's build");
    write_file(&copy.join("StdProofs/Stale.lean"), "stale");
    write_file(&copy.join(".solcore/Sol/Std.lean"), "stale");
    let output = invoke();
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 0 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    assert_names(&copy.join("StdProofs"), &["Law.lean"]);
    assert_names(&copy.join(".solcore"), &["SolStd"]);
    assert_eq!(
        fs::read_to_string(copy.join(".lake/build/trace")).unwrap(),
        "the copy's build"
    );

    fs::write(proofs.join("lean-toolchain"), "leanprover/lean4:v4.0.0\n").unwrap();
    let output = invoke();
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    for part in [
        format!(
            "{}` use Lean toolchain `leanprover/lean4:v4.33.1`",
            copy.join("lean-toolchain").display()
        ),
        format!(
            "{}` is `leanprover/lean4:v4.0.0`",
            proofs.join("lean-toolchain").display()
        ),
    ] {
        assert!(error.contains(&part), "{error}");
    }
    fs::write(proofs.join("lean-toolchain"), LEAN_TOOLCHAIN).unwrap();
    assert_success(&invoke());

    fs::remove_dir_all(&source).unwrap();
    let output = invoke();
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(
        error.contains(&format!("has no proofs directory `{}`", source.display())),
        "{error}"
    );
}

#[test]
fn prove_writes_std_alone_and_loads_it_for_the_std_package() {
    // A copy of std's sources whose directory holds the manifest, as std/solcore.toml does.
    let dir = tempfile::tempdir().unwrap();
    let std = dir.path().join("std");
    copy_sol_files(Path::new(STD_ROOT), &std);
    fs::write(
        std.join("solcore.toml"),
        "[package]\nname = 'std'\nlibrary = 'std'\n",
    )
    .unwrap();
    let proofs = std.join("proofs");
    // A loader under the root `Sol`, from before std's loader had a root of its own.
    write_file(&proofs.join(".solcore/Sol/Std.lean"), "old");

    let output = run(prove(&proofs).arg("--no-build"));
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 2 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    assert_names(&proofs.join(".solcore"), &["SolStd"]);
    let sol = proofs.join(".solcore/SolStd");
    assert_names(&sol, &["Std.lean", "std.sail.json"]);
    let text = fs::read_to_string(sol.join("std.sail.json")).unwrap();
    assert_eq!(text, include_str!("fixtures/sail/std.sail.json"));
    let doc: Value = serde_json::from_str(&text).unwrap();
    let hash = doc["hash"].as_str().unwrap();
    assert_eq!(
        fs::read_to_string(sol.join("Std.lean")).unwrap(),
        format!(
            "import Solcore.Prove.Project.Load\n\nsolcore_load_project Sol.Std from \"std.sail.json\" hash \"{hash}\"\n"
        )
    );

    // `--std-root` replaces the manifest's directory: a changed body changes the document.
    let edited = dir.path().join("edited");
    copy_sol_files(Path::new(STD_ROOT), &edited);
    let source = fs::read_to_string(edited.join("std.sol")).unwrap();
    let changed = source.replace(
        "        case false {\n            return true;\n        }\n        case true {\n            return false;",
        "        case false {\n            return false;\n        }\n        case true {\n            return false;",
    );
    assert_ne!(changed, source);
    fs::write(edited.join("std.sol"), changed).unwrap();
    let output = run(prove(&proofs)
        .arg("--no-build")
        .arg("--std-root")
        .arg(&edited));
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        "solcore prove: 2 files written\nsolcore prove: nothing was checked (--no-build)\n"
    );
    let doc: Value = serde_json::from_slice(&fs::read(sol.join("std.sail.json")).unwrap()).unwrap();
    assert_ne!(doc["hash"].as_str().unwrap(), hash);
}

#[test]
fn prove_refuses_an_entry_or_libraries_for_the_std_package() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for (config, diagnostic) in [
        (
            "library = 'std'\nentry = 'std.sol'",
            "`package.entry` is not allowed for std",
        ),
        (
            "library = 'std'\n[libraries]\nextra = 'libs/extra'",
            "`libraries` is not allowed for std",
        ),
        (
            "library = 'other'",
            "`package.library` must be \"main\" or \"std\"",
        ),
    ] {
        fs::write(
            root.join("solcore.toml"),
            format!("[package]\nname = 'std'\n{config}\n"),
        )
        .unwrap();
        let output = run(prove(root).arg("--no-build"));
        assert_eq!(output.status.code(), Some(1));
        assert!(stderr(&output).contains(diagnostic), "{}", stderr(&output));
        assert!(!root.join("proofs/.solcore").exists());
    }
}

#[test]
fn cli_help_documents_prove_and_emit_sail() {
    let project = project();
    let general = run(cli(project.path()).arg("--help"));
    assert_success(&general);
    let help = String::from_utf8(general.stdout).unwrap();
    assert!(help.contains("prove [OPTIONS]"));
    assert!(help.contains("Generate Lean loaders and check proofs"));
    assert!(help.contains("--emit-sail"));
    let subcommand = run(prove(project.path()).arg("--help"));
    assert_success(&subcommand);
    let help = String::from_utf8(subcommand.stdout).unwrap();
    assert!(help.contains("--manifest-path"));
    assert!(help.contains("--std-root"));
    assert!(help.contains("--no-build"));
    assert!(help.contains("--allow-unpinned-solcore-lean"));
    assert!(help.contains("checks every theorem"));
    assert!(help.contains("through Lean's kernel"));
    assert!(help.contains("without running Lake or the proof check"));
}

fn project() -> TempDir {
    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::create_dir(root.join("proofs")).unwrap();
    fs::write(root.join("src/main.sol"), SOURCE).unwrap();
    fs::write(root.join("solcore.toml"), MANIFEST).unwrap();
    fs::write(root.join("proofs/Main.lean"), PROOFS).unwrap();
    fs::write(root.join("proofs/lakefile.toml"), LAKEFILE).unwrap();
    fs::write(root.join("proofs/lean-toolchain"), LEAN_TOOLCHAIN).unwrap();
    project
}

fn copy_sol_files(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap();
        // std's own proofs project holds no module.
        if path.is_dir() && name != "proofs" {
            copy_sol_files(&path, &to.join(name));
        } else if path.extension().is_some_and(|extension| extension == "sol") {
            fs::copy(&path, to.join(name)).unwrap();
        }
    }
}

fn cli(dir: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_solcore"));
    command.current_dir(dir).env_remove("SOLCORE_STD");
    command
}

fn prove(dir: &Path) -> Command {
    let mut command = cli(dir);
    command.arg("prove");
    command
}

fn run(command: &mut Command) -> Output {
    command.output().expect("run solcore")
}

fn assert_success(output: &Output) {
    assert!(
        output.status.success(),
        "{}\n{}",
        output.status,
        stderr(output)
    );
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_names(dir: &Path, expected: &[&str]) {
    let files: BTreeSet<_> = fs::read_dir(dir)
        .unwrap()
        .map(|entry| PathBuf::from(entry.unwrap().file_name()))
        .collect();
    assert_eq!(files, expected.iter().map(PathBuf::from).collect());
}

fn check_loader(
    sol: &Path,
    library: &str,
    segment: &str,
    dependency: Option<(&str, &str)>,
) -> String {
    let json = format!("{library}.sail.json");
    let doc: Value = serde_json::from_slice(&fs::read(sol.join(&json)).unwrap()).unwrap();
    assert_eq!(doc["library"], library);
    let hash = doc["hash"].as_str().unwrap();
    let loader = fs::read_to_string(sol.join(format!("{segment}.lean"))).unwrap();
    let dependencies: Vec<_> = doc["depends"]
        .as_array()
        .unwrap()
        .iter()
        .map(|dep| dep["library"].as_str().unwrap())
        .collect();
    assert_eq!(dependencies, dependency.map(|(name, _)| name).as_slice());
    let import = dependency.map_or_else(String::new, |(_, module)| format!("import {module}\n"));
    let expected = format!(
        "import Solcore.Prove.Project.Load\n{import}\nsolcore_load_project Sol.{segment} from \"{json}\" hash \"{hash}\"\n"
    );
    assert_eq!(loader, expected, "{segment}.lean");
    loader
}

fn count_files(dir: &Path) -> usize {
    fs::read_dir(dir)
        .unwrap()
        .map(|entry| {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                count_files(&entry.path())
            } else {
                1
            }
        })
        .sum()
}

/// A `lake` that logs its arguments, one line a call, and answers from the environment: a build
/// writes to stdout and stderr and exits with `LAKE_CODE`; a probe (`build --no-build --quiet`)
/// refuses the paths in `LAKE_UNKNOWN` as targets and finds those in `LAKE_STALE` out of date;
/// `resolve-deps` writes a manifest naming `SOLCORE_LEAN` as solcore-lean unless there is one, as
/// Lake keeps a path dependency's entry. With it come a git checkout standing for solcore-lean
/// and a std root whose proofs name its commit. The checker reports the number of path
/// arguments unless `CHECK_REPLY` overrides its output and exits with `CHECK_CODE`.
#[cfg(unix)]
struct FakeLake {
    bin: PathBuf,
    log: PathBuf,
    checkout: PathBuf,
    commit: String,
    std: PathBuf,
}

#[cfg(unix)]
impl FakeLake {
    fn new(root: &Path) -> Self {
        use std::os::unix::fs::PermissionsExt;

        let bin = root.join("bin");
        fs::create_dir_all(&bin).unwrap();
        let lake = bin.join("lake");
        fs::write(
            &lake,
            r#"#!/bin/sh
echo "$*" >> "$LAKE_LOG"
if [ "$1" = resolve-deps ]; then
    [ -f lake-manifest.json ] && exit 0
    [ -n "$SOLCORE_LEAN" ] || { echo 'set SOLCORE_LEAN' >&2; exit 1; }
    printf '{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "scope": "", "name": "«solcore-lean»", "manifestFile": "lake-manifest.json", "inherited": false, "dir": "%s", "configFile": "lakefile.lean"}, {"type": "path", "scope": "", "name": "StdProofs", "manifestFile": "lake-manifest.json", "inherited": false, "dir": ".solcore/StdProofs", "configFile": "lakefile.lean"}], "name": "Proofs", "lakeDir": ".lake", "fixedToolchain": false}\n' "$SOLCORE_LEAN" > lake-manifest.json
    exit 0
fi
if [ "$1" = env ]; then
    [ "$2 $3 $4" = "lean -j1 --run" ] || exit 92
    [ "$5" = "$SOLCORE_LEAN/scripts/check-project-proofs.lean" ] && [ -f "$5" ] && [ "$6" = v1 ] || exit 93
    shift 6
    [ "$#" -gt 0 ] || exit 94
    for file in "$@"; do [ -f "$file" ] || exit 95; done
    if [ -n "$CHECK_ERROR" ]; then printf '%s\n' "$CHECK_ERROR" >&2; fi
    if [ "${CHECK_REPLY+x}" = x ]; then
        printf '%s' "$CHECK_REPLY"
    else
        printf 'solcore-proofs-v1 %s 7\n' "$#"
    fi
    if [ "$CHECK_CODE" = TERM ]; then kill -TERM "$$"; fi
    exit "${CHECK_CODE:-0}"
fi
if [ "$1 $2 $3" = "build --no-build --quiet" ]; then
    shift 3
    for file in "$@"; do
        case " $LAKE_UNKNOWN " in *" $file "*) echo "error: unknown target \`$file\`" >&2; exit 1;; esac
    done
    for file in "$@"; do
        case " $LAKE_STALE " in *" $file "*) echo "error: target is out-of-date and needs to be rebuilt"; exit 3;; esac
    done
    exit 0
fi
[ "$1" = build ] && [ "$2" = @ ] || exit 90
[ -f .solcore/StdProofs/lakefile.lean ] || [ -f .solcore/SolStd/Std.lean ] || exit 91
echo 'lake stdout'
echo 'lake stderr' >&2
if [ "$LAKE_REMOVE_AFTER_BUILD" = 1 ]; then /bin/rm "$0" || exit 96; fi
exit "${LAKE_CODE:-0}"
"#,
        )
        .unwrap();
        fs::set_permissions(&lake, fs::Permissions::from_mode(0o755)).unwrap();
        let log = root.join("lake.log");

        let checkout = root.join("solcore-lean");
        write_file(&checkout.join("Solcore.lean"), "-- solcore-lean\n");
        write_file(
            &checkout.join("scripts/check-project-proofs.lean"),
            "-- checker\n",
        );
        git(&checkout, &["init", "-q"]);
        git(
            &checkout,
            &["add", "Solcore.lean", "scripts/check-project-proofs.lean"],
        );
        git(&checkout, &["commit", "-qm", "solcore-lean"]);
        let commit = git(&checkout, &["rev-parse", "HEAD"]);

        let std = root.join("pinned-std");
        copy_sol_files(Path::new(STD_ROOT), &std);
        for (file, text) in [
            ("lean-toolchain", LEAN_TOOLCHAIN),
            ("lakefile.lean", "import Lake\n"),
            ("StdProofs.lean", "import StdProofs.Law\n"),
            ("StdProofs/Law.lean", "theorem law : True := trivial\n"),
            ("solcore-lean.commit", &format!("{commit}\n")),
        ] {
            write_file(&std.join("proofs").join(file), text);
        }
        Self {
            bin,
            log,
            checkout,
            commit,
            std,
        }
    }

    /// `solcore prove` in a project, with this std root.
    fn prove(&self, dir: &Path) -> Command {
        let mut command = self.prove_std(dir);
        command.arg("--std-root").arg(&self.std);
        command
    }

    /// `solcore prove` with the std root the manifest gives.
    fn prove_std(&self, dir: &Path) -> Command {
        let _ = fs::remove_file(&self.log);
        let mut command = prove(dir);
        let path = std::env::var_os("PATH").unwrap_or_default();
        let path = std::env::join_paths(
            std::iter::once(self.bin.clone()).chain(std::env::split_paths(&path)),
        )
        .unwrap();
        command
            .env("PATH", path)
            .env_remove("LAKE_REMOVE_AFTER_BUILD")
            .env_remove("CHECK_ERROR")
            .env_remove("CHECK_REPLY")
            .env_remove("CHECK_CODE")
            .env("LAKE_LOG", &self.log)
            .env("SOLCORE_LEAN", &self.checkout);
        command
    }

    fn check_call(&self, paths: &str) -> String {
        let checkout = fs::canonicalize(&self.checkout).unwrap();
        format!(
            "env lean -j1 --run {}/scripts/check-project-proofs.lean v1 {paths}",
            checkout.display()
        )
    }

    fn calls(&self) -> Vec<String> {
        fs::read_to_string(&self.log)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect()
    }
}

/// git in `dir`, with an identity and no hooks or signing of the user's.
fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args([
            "-c",
            "user.name=solcore",
            "-c",
            "user.email=solcore@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.hooksPath=/dev/null",
        ])
        .args(args)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .expect("run git");
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

/// The `.lean` files of the project's copy of std's proofs that a run checks, in its order.
fn std_copy_files(proofs: &Path) -> Vec<String> {
    fn walk(dir: &Path, relative: &str, top: bool, files: &mut Vec<String>) {
        let mut entries = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap())
            .collect::<Vec<_>>();
        entries.sort_by_key(fs::DirEntry::file_name);
        for entry in entries {
            let name = entry.file_name().into_string().unwrap();
            if name == ".lake" || top && name == "lakefile.lean" {
                continue;
            }
            let path = format!("{relative}/{name}");
            if entry.file_type().unwrap().is_dir() {
                walk(&entry.path(), &path, false, files);
            } else if name.ends_with(".lean") {
                files.push(path);
            }
        }
    }
    let mut files = Vec::new();
    walk(
        &proofs.join(".solcore/StdProofs"),
        ".solcore/StdProofs",
        true,
        &mut files,
    );
    files
}

fn write_file(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}
