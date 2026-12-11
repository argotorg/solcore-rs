use std::{fs, path::Path, process::Command};

fn main() {
    let lock_path = "../../Cargo.lock";
    println!("cargo:rerun-if-changed={lock_path}");
    if let Ok(lock) = fs::read_to_string(lock_path)
        && let Some(commit) = sonatina_commit(&lock)
    {
        println!("cargo:rustc-env=SOLCORE_SONATINA_COMMIT={commit}");
    }

    // Both a regular checkout and a linked worktree have a .git entry here.
    if !Path::new("../../.git").exists() {
        return;
    }
    if let Some(commit) = git(&["rev-parse", "--verify", "HEAD"]) {
        println!("cargo:rustc-env=SOLCORE_GIT_COMMIT={commit}");
    }
    let branch = git(&["symbolic-ref", "--quiet", "HEAD"]);
    for name in ["HEAD", "logs/HEAD", "packed-refs"]
        .into_iter()
        .chain(branch.as_deref())
    {
        if let Some(path) = git(&["rev-parse", "--path-format=absolute", "--git-path", name])
            && Path::new(&path).exists()
        {
            println!("cargo:rerun-if-changed={path}");
        }
    }
}

fn sonatina_commit(lock: &str) -> Option<&str> {
    let package = lock.split("[[package]]").find(|package| {
        package
            .lines()
            .any(|line| line == "name = \"sonatina-codegen\"")
    })?;
    let source = package
        .lines()
        .find_map(|line| line.strip_prefix("source = \"git+"))?
        .strip_suffix('"')?;
    source.rsplit_once('#').map(|(_, commit)| commit)
}

fn git(args: &[&str]) -> Option<String> {
    let output = Command::new("git")
        .current_dir("../..")
        .args(args)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(String::from_utf8(output.stdout).ok()?.trim().to_owned())
}
