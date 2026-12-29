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
    // Keep the file count independent of a local build of std.
    fs::create_dir_all(generated.join("StdProofs/.lake/build")).unwrap();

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
        let lake = FakeLake::new(&root.join("compiler"));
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

fn missing_lake() -> String {
    format!(
        "could not find `lake` on PATH\n\
         Install elan. It installs `{}` from `lean-toolchain`, including Lake.\n",
        LEAN_TOOLCHAIN.trim()
    )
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
    assert!(stderr(&output).ends_with(&missing_lake()), "{output:?}");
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

/// Lake lists a library's modules by reading the directory its `andSubmodules` pattern names
/// and stops when that directory is absent.
#[test]
fn template_has_the_directory_its_library_pattern_reads() {
    let proofs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/template/proofs");
    let lakefile = fs::read_to_string(proofs.join("lakefile.lean")).unwrap();
    assert!(lakefile.contains("globs := #[.andSubmodules `Main]"));
    assert!(
        proofs.join("Main").is_dir(),
        "the template's `Main` library reads `proofs/Main/`"
    );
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
            "resolve-deps -R".to_owned(),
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
    let script = fs::canonicalize(lake.lean.join("scripts/check-project-proofs.lean")).unwrap();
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
    let output = run(&mut lake.prove(root));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).ends_with(&format!(
        "solcore prove: missing checker `{}`\n",
        script.display()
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
    // The stub removes itself after a successful build.
    let output = run(lake
        .prove(root)
        .env("PATH", &lake.bin)
        .env("LAKE_REMOVE_AFTER_BUILD", "1"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(error.contains("solcore prove: built "), "{error}");
    assert!(error.ends_with(&missing_lake()), "{error}");
    assert!(!error.contains("solcore prove: checked"), "{error}");
    assert_eq!(lake.calls().len(), 2);
}

#[cfg(unix)]
#[test]
fn prove_uses_the_manifest_checker_and_preserves_paths_with_spaces() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(&root.join("source tree"));
    write_file(&root.join("proofs/Main/With space.lean"), "import Main\n");
    let manifest = serde_json::json!({
        "packagesDir": ".lake/packages",
        "packages": [{"name": "«solcore-lean»", "type": "path", "dir": "../source tree/lean"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    let output = run(&mut lake.prove(root));
    assert_success(&output);
    let calls = lake.calls();
    assert_eq!(
        calls[2],
        lake.check_call("Main/With space.lean Main.lean .solcore/Sol/Main.lean")
    );
    assert!(stderr(&output).ends_with("checked 7 theorems and replayed 3 project modules\n"));
    let output = run(lake
        .prove(root)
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
            "resolve-deps -R".to_owned(),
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
    let output = run(lake
        .prove(root)
        .env("LAKE_RESOLVE_ERROR", "resolution failed"));
    assert_eq!(output.status.code(), Some(1));
    let error = stderr(&output);
    assert!(error.contains("resolution failed"), "{error}");
    assert!(error.contains("`lake resolve-deps` in"), "{error}");
    assert_eq!(lake.calls(), ["resolve-deps -R"]);
}

#[cfg(unix)]
#[test]
fn prove_accepts_the_bare_solcore_lean_name_and_a_relative_path() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let manifest = serde_json::json!({
        "packages": [{"name": "solcore-lean", "type": "path", "dir": "../lean"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    assert_success(&run(&mut lake.prove(root)));
}

#[cfg(unix)]
#[test]
fn prove_rejects_another_configuration_file_for_the_lean_library() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let manifest = serde_json::json!({
        "packages": [{"name": "solcore-lean", "type": "path", "dir": lake.lean,
                      "configFile": "../other/lakefile.lean"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    let output = run(&mut lake.prove(root));
    assert_eq!(output.status.code(), Some(1));
    assert!(
        stderr(&output)
            .contains("must use its own `lakefile.lean`, found `../other/lakefile.lean`")
    );
    assert_eq!(lake.calls(), ["resolve-deps"]);
}

#[cfg(unix)]
#[test]
fn prove_rejects_a_git_dependency_for_the_lean_library() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let manifest = serde_json::json!({
        "packages": [{"name": "«solcore-lean»", "type": "git"}]
    });
    fs::write(root.join("proofs/lake-manifest.json"), manifest.to_string()).unwrap();
    let output = run(&mut lake.prove(root));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("expected a path for package"));
    assert_eq!(lake.calls(), ["resolve-deps"]);
}

#[cfg(unix)]
#[test]
fn prove_uses_the_package_beside_std_and_rejects_stale_manifests() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let manifest = root.join("proofs/lake-manifest.json");
    let other = root.join("another package");
    write_file(&other.join("lakefile.lean"), "import Lake\n");
    write_file(
        &other.join("scripts/check-project-proofs.lean"),
        "-- checker\n",
    );
    let other = fs::canonicalize(other).unwrap();

    write_file(&lake.lean.join("Extra.lean"), "-- new\n");
    let output = run(lake.prove(root).env("SOLCORE_LEAN", &other));
    assert_success(&output);
    assert!(stderr(&output).contains(&format!(
        "solcore prove: Lean library at {}\n",
        lake.lean.display()
    )));
    assert_eq!(lake.calls()[0], "resolve-deps -R");
    assert_success(&run(lake.prove(root).env("SOLCORE_LEAN", "../lean")));

    let overrides = root.join("proofs/.lake/package-overrides.json");
    let entries = serde_json::json!({
        "version": "1.2.0",
        "packages": [{"name": "«solcore-lean»", "inherited": false, "type": "path", "dir": other}]
    });
    write_file(&overrides, &entries.to_string());
    let output = run(&mut lake.prove(root));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("package-overrides.json"));
    assert_eq!(lake.calls(), ["resolve-deps"]);
    fs::remove_file(overrides).unwrap();

    fs::write(&manifest, entries.to_string()).unwrap();
    let output = run(lake.prove(root).env("SOLCORE_LEAN", &other));
    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains(&format!(
        "at `{}`, but SOLCORE_LEAN for this build is `{}`. Remove the manifest and rerun `solcore prove`",
        other.display(),
        lake.lean.display()
    )));
    assert_eq!(lake.calls(), ["resolve-deps"]);
    fs::remove_file(manifest).unwrap();
    assert_success(&run(&mut lake.prove(root)));
    assert_eq!(lake.calls()[0], "resolve-deps -R");
}

#[cfg(unix)]
#[test]
fn prove_reports_the_missing_library_beside_std_before_running_lake() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let other = root.join("elsewhere");
    fs::rename(&lake.lean, &other).unwrap();
    let check_missing = || {
        let output = run(lake.prove(root).env("SOLCORE_LEAN", &other));
        assert_eq!(output.status.code(), Some(1));
        assert!(stderr(&output).contains(&format!(
            "missing Lean library (expected `{}`)",
            lake.lean.join("lakefile.lean").display()
        )));
        assert!(!lake.log.exists());
    };
    check_missing();
    fs::create_dir(&lake.lean).unwrap();
    check_missing();
    assert_success(&run(lake.prove(root).arg("--no-build")));
    assert!(!lake.log.exists());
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
    assert_success(&run(lake.prove_std(&proofs).arg("--no-build")));
    assert!(!lake.log.exists());
    let output = run(&mut lake.prove_std(&proofs));
    assert_success(&output);
    assert_eq!(
        lake.calls(),
        [
            "resolve-deps -R".to_owned(),
            "build @ StdProofs/Law.lean StdProofs.lean .solcore/SolStd/Std.lean".to_owned(),
            lake.check_call("StdProofs/Law.lean StdProofs.lean .solcore/SolStd/Std.lean")
        ]
    );
    assert!(stderr(&output).contains(&format!(
        "solcore prove: Lean library at {}\n",
        lake.lean.display()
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
        (".lake/lakefile.olean", "configuration"),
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

    let build = source.join(".lake/build");
    write_file(&build.join("trace"), "std's build");
    let output = invoke();
    assert_success(&output);
    assert_eq!(
        stderr(&output),
        format!(
            "solcore prove: 0 files written\n\
             solcore prove: copied std's built proofs from `{}`\n\
             solcore prove: nothing was checked (--no-build)\n",
            build.display()
        )
    );
    assert_names(&copy.join(".lake"), &["build"]);
    assert_eq!(
        fs::read_to_string(copy.join(".lake/build/trace")).unwrap(),
        "std's build"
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
            "{}` use Lean toolchain `leanprover/lean4:v4.37.0`",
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

#[cfg(unix)]
#[test]
fn prove_takes_stds_build_once_from_a_read_only_tree() {
    use std::os::unix::fs::PermissionsExt;

    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let source = lake.std.join("proofs/.lake/build");
    let copy = root.join("proofs/.solcore/StdProofs/.lake");
    let files = [
        ("lib/lean/StdProofs.olean", "module"),
        ("lib/lean/StdProofs.trace", "trace"),
        ("ir/StdProofs.c", "generated C"),
    ];
    for (name, contents) in files {
        write_file(&source.join(name), contents);
    }
    write_file(&copy.join(".solcore-build/interrupted"), "partial");
    let mut dirs = vec![lake.std.clone()];
    let mut paths = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else {
                fs::set_permissions(path, fs::Permissions::from_mode(0o444)).unwrap();
            }
        }
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).unwrap();
        paths.push(dir);
    }
    let output = run(&mut lake.prove(root));
    for dir in paths {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o755)).unwrap();
    }
    assert_success(&output);
    let message = format!(
        "solcore prove: copied std's built proofs from `{}`",
        source.display()
    );
    assert_eq!(
        stderr(&output)
            .lines()
            .filter(|&line| line == message)
            .count(),
        1
    );
    assert_names(&copy, &["build"]);
    assert_names(&copy.join("build"), &["ir", "lib"]);
    assert_names(&source, &["ir", "lib"]);
    assert_names(&lake.std.join("proofs/.lake"), &["build"]);
    for (name, contents) in files {
        assert_eq!(
            fs::read_to_string(copy.join("build").join(name)).unwrap(),
            contents
        );
        assert_eq!(fs::read_to_string(source.join(name)).unwrap(), contents);
    }

    let trace = copy.join("build/lib/lean/StdProofs.trace");
    fs::write(&trace, "project").unwrap();
    fs::remove_file(copy.join("build/ir/StdProofs.c")).unwrap();
    write_file(&copy.join(".solcore-build/interrupted"), "partial");
    let output = run(&mut lake.prove(root));
    assert_success(&output);
    assert!(!stderr(&output).contains("std's built proofs"));
    assert_names(&copy, &["build"]);
    assert_names(&copy.join("build/ir"), &[]);
    assert_eq!(fs::read_to_string(trace).unwrap(), "project");
    assert_eq!(
        fs::read_to_string(source.join("lib/lean/StdProofs.trace")).unwrap(),
        "trace"
    );
}

#[cfg(unix)]
#[test]
fn prove_discards_a_partial_std_build_and_still_runs_lake() {
    let project = project();
    let root = project.path();
    let lake = FakeLake::new(root);
    let source = lake.std.join("proofs/.lake/build");
    let copy = root.join("proofs/.solcore/StdProofs/.lake");
    write_file(&source.join("ir/StdProofs.c"), "first");
    fs::create_dir(source.join("lib")).unwrap();
    std::os::unix::fs::symlink("../ir/StdProofs.c", source.join("lib/link")).unwrap();
    let output = run(&mut lake.prove(root));
    assert_success(&output);
    let error = stderr(&output);
    let warning = format!(
        "could not copy std's built proofs from `{}`",
        source.display()
    );
    assert_eq!(
        error.lines().filter(|line| line.contains(&warning)).count(),
        1
    );
    assert!(error.contains("Lake can build them from source."));
    assert!(error.contains("solcore prove: checked"));
    assert_names(&copy, &[]);
    assert_names(&source, &["ir", "lib"]);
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
    assert!(help.contains("lean/ beside the selected std directory"));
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
/// `resolve-deps` records `SOLCORE_LEAN` in the manifest unless one already exists.
/// Every call must see the expected absolute package path, including build failure
/// probes. The checker reports the number of path arguments unless `CHECK_REPLY`
/// overrides its output and exits with `CHECK_CODE`.
#[cfg(unix)]
struct FakeLake {
    bin: PathBuf,
    log: PathBuf,
    lean: PathBuf,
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
[ "$SOLCORE_LEAN" = "$EXPECTED_LEAN" ] || exit 97
if [ "$1" = resolve-deps ]; then
    if [ -n "$LAKE_RESOLVE_ERROR" ]; then echo "$LAKE_RESOLVE_ERROR" >&2; exit 1; fi
    [ -f lake-manifest.json ] && exit 0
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

        let lean = root.join("lean");
        write_file(&lean.join("lakefile.lean"), "import Lake\n");
        write_file(&lean.join("Solcore.lean"), "-- Lean library\n");
        write_file(
            &lean.join("scripts/check-project-proofs.lean"),
            "-- checker\n",
        );
        let lean = fs::canonicalize(lean).unwrap();
        let std = root.join("test-std");
        copy_sol_files(Path::new(STD_ROOT), &std);
        for (file, text) in [
            ("lean-toolchain", LEAN_TOOLCHAIN),
            ("lakefile.lean", "import Lake\n"),
            ("StdProofs.lean", "import StdProofs.Law\n"),
            ("StdProofs/Law.lean", "theorem law : True := trivial\n"),
        ] {
            write_file(&std.join("proofs").join(file), text);
        }
        Self {
            bin,
            log,
            lean,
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
            .env_remove("LAKE_RESOLVE_ERROR")
            .env("EXPECTED_LEAN", &self.lean);
        command
    }

    fn check_call(&self, paths: &str) -> String {
        format!(
            "env lean -j1 --run {}/scripts/check-project-proofs.lean v1 {paths}",
            self.lean.display()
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
