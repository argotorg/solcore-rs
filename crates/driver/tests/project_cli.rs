use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

fn run(dir: &Path, args: &[&str], code: i32) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_solcore"))
        .current_dir(dir)
        .env_remove("SOLCORE_STD")
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?}: {output:?}");
    output
}

fn paths(root: &Path, skip: &[&str]) -> BTreeSet<PathBuf> {
    let mut paths = BTreeSet::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(root.join(&dir)).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name();
            if skip.iter().any(|&ignored| name == ignored) {
                continue;
            }
            let path = dir.join(name);
            if entry.file_type().unwrap().is_dir() {
                dirs.push(path.clone());
            }
            paths.insert(path);
        }
    }
    paths
}

fn assert_template(project: &Path) {
    let template = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/template");
    let expected = paths(&template, &[".lake", ".solcore", "lake-manifest.json"]);
    assert_eq!(paths(project, &[]), expected);
    for path in expected {
        if template.join(&path).is_file() {
            assert_eq!(
                fs::read(project.join(&path)).unwrap(),
                fs::read(template.join(&path)).unwrap(),
                "{}",
                path.display()
            );
        }
    }
}

#[test]
fn new_writes_the_template_and_prove_generates_both_loaders() {
    let dir = tempfile::tempdir().unwrap();
    let output = run(dir.path(), &["new", "projects/my project"], 0);
    let message = String::from_utf8(output.stderr).unwrap();
    assert!((2..=3).contains(&message.lines().count()));
    assert!(message.contains("src/main.sol") && message.contains("solcore prove"));
    let project = dir.path().join("projects/my project");
    assert_template(&project);

    run(&project, &["prove", "--no-build"], 0);
    let generated = project.join("proofs/.solcore");
    for file in [
        "Sol/Main.lean",
        "Sol/main.sail.json",
        "StdProofs/.solcore/SolStd/Std.lean",
        "StdProofs/.solcore/SolStd/std.sail.json",
    ] {
        assert!(generated.join(file).is_file(), "{file}");
    }
}

#[test]
fn new_refuses_an_empty_directory_and_init_uses_it_by_default() {
    let dir = tempfile::tempdir().unwrap();
    let output = run(dir.path(), &["new", "."], 1);
    assert!(String::from_utf8_lossy(&output.stderr).contains("already exists"));
    assert!(paths(dir.path(), &[]).is_empty());
    run(dir.path(), &["init"], 0);
    assert_template(dir.path());
}

#[test]
fn an_existing_file_cannot_be_the_project_directory() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("occupied");
    fs::write(&file, "keep").unwrap();
    for command in ["new", "init"] {
        let output = run(dir.path(), &[command, "occupied"], 1);
        assert!(String::from_utf8_lossy(&output.stderr).contains("`occupied`"));
        assert_eq!(fs::read(&file).unwrap(), b"keep");
    }
}

#[test]
fn init_creates_a_missing_directory_and_keeps_unrelated_files() {
    let dir = tempfile::tempdir().unwrap();
    run(dir.path(), &["init", "missing"], 0);
    assert_template(&dir.path().join("missing"));

    let project = dir.path().join("existing");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(project.join("src/other.sol"), "keep").unwrap();
    run(dir.path(), &["init", "existing"], 0);
    assert_eq!(fs::read(project.join("src/other.sol")).unwrap(), b"keep");
    assert!(project.join("src/main.sol").is_file());
}

#[test]
fn a_missing_parent_before_dot_dot_cannot_hide_conflicts() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("existing")).unwrap();
    fs::write(root.join("existing/solcore.toml"), "keep").unwrap();
    let before = paths(root, &[]);
    let output = run(root, &["init", "missing/../existing"], 1);
    assert!(String::from_utf8_lossy(&output.stderr).contains("solcore.toml"));
    assert_eq!(paths(root, &[]), before);
}

#[test]
fn init_names_every_conflict_before_writing_anything() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("proofs")).unwrap();
    let conflicts = ["solcore.toml", "proofs/Main.lean", "proofs/Main", "src"];
    for path in conflicts {
        fs::write(root.join(path), path).unwrap();
    }
    let before = paths(root, &[]);
    let output = run(root, &["init"], 1);
    let error = String::from_utf8(output.stderr).unwrap();
    assert_eq!(paths(root, &[]), before);
    for path in conflicts {
        // The driver names a conflict with the platform's separators.
        let shown: PathBuf = Path::new(".").join(path).components().collect();
        assert!(error.contains(&format!("`{}`", shown.display())), "{error}");
        assert_eq!(fs::read_to_string(root.join(path)).unwrap(), path);
    }
}

#[cfg(unix)]
#[test]
fn init_refuses_dangling_links_and_links_to_other_directories() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("other")).unwrap();
    symlink("other", root.join("src")).unwrap();
    symlink("missing", root.join("README.md")).unwrap();
    let before = paths(root, &[]);
    let output = run(root, &["init"], 1);
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        error.contains("README.md") && error.contains("src"),
        "{error}"
    );
    assert_eq!(paths(root, &[]), before);
}

#[test]
fn project_help_and_invalid_arguments_leave_the_directory_empty() {
    let dir = tempfile::tempdir().unwrap();
    let help = String::from_utf8(run(dir.path(), &["--help"], 0).stdout).unwrap();
    for (command, usage) in [("new", "new <path>"), ("init", "init [<path>]")] {
        assert!(help.contains(usage));
        let output = run(dir.path(), &[command, "--help"], 0);
        assert!(String::from_utf8_lossy(&output.stdout).contains(usage));
        for args in [
            &[command, "one", "two"][..],
            &[command, "--bad"],
            &[command, ""],
        ] {
            let output = run(dir.path(), args, 2);
            assert!(String::from_utf8_lossy(&output.stderr).contains(usage));
        }
    }
    run(dir.path(), &["new"], 2);
    assert!(paths(dir.path(), &[]).is_empty());
}
