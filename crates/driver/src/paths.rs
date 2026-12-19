use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Component, Path, PathBuf},
};

use hir::input::SourceFile;
use nameres::ModuleFsSnapshot;
use url::Url;

use crate::{args::Args, db::DriverDb};

pub(crate) fn resolve_main_root(args: &Args, input_path: &Path) -> Result<PathBuf, String> {
    match &args.main_root {
        Some(path) => {
            absolutize(path).map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))
        }
        None => Ok(input_path
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."))),
    }
}

pub(crate) fn resolve_std_root(args: &Args) -> Result<PathBuf, String> {
    if let Some(path) = &args.std_root {
        let resolved = absolutize(path)
            .map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))?;
        return validate_configured_std_root(resolved, "--std-root");
    }
    if let Some(path) = env::var_os("SOLCORE_STD").filter(|value| !value.is_empty()) {
        let path = PathBuf::from(path);
        let resolved = absolutize(&path)
            .map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))?;
        return validate_configured_std_root(resolved, "SOLCORE_STD");
    }
    resolve_default_std_root(current_exe_std_root(), repo_root().join("std"))
}

fn resolve_default_std_root(
    exe_candidate: Option<PathBuf>,
    checkout_candidate: PathBuf,
) -> Result<PathBuf, String> {
    if let Some(path) = &exe_candidate
        && path.is_dir()
    {
        return Ok(path.clone());
    }
    if checkout_candidate.is_dir() {
        return Ok(checkout_candidate);
    }
    let mut probed = Vec::new();
    if let Some(path) = exe_candidate {
        probed.push(format!("`{}`", path.display()));
    }
    probed.push(format!("`{}`", checkout_candidate.display()));
    Err(format!(
        "could not locate the Solcore standard library; probed {}. Install the `std` directory next to the executable, pass --std-root DIR, or set SOLCORE_STD to an existing directory",
        probed.join(" and ")
    ))
}

fn validate_configured_std_root(path: PathBuf, source: &str) -> Result<PathBuf, String> {
    if path.is_dir() {
        return Ok(path);
    }
    let reason = if path.exists() {
        "is not a directory"
    } else {
        "does not exist"
    };
    Err(format!(
        "Solcore standard library root from {source} {reason}: `{}`; pass --std-root DIR or set SOLCORE_STD to an existing directory",
        path.display()
    ))
}

fn current_exe_std_root() -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    let dir = exe.parent()?;
    Some(dir.join("std"))
}

pub(crate) fn source_file_for_path(
    db: &DriverDb,
    path: &Path,
    source: String,
) -> Result<SourceFile, String> {
    let url = Url::from_file_path(path)
        .map_err(|()| format!("failed to convert `{}` into file URL", path.display()))?;
    Ok(SourceFile::new(db, url, Some(source)))
}

pub(crate) fn module_fs_snapshot_for_roots<'a>(
    db: &DriverDb,
    roots: impl IntoIterator<Item = &'a Path>,
    mut on_error: impl FnMut(&Path, std::io::Error),
) -> ModuleFsSnapshot {
    let mut existing_files = BTreeSet::new();
    let mut sibling_stems = BTreeMap::<PathBuf, BTreeSet<String>>::new();
    for root in roots {
        collect_module_fs_snapshot(
            root,
            &mut existing_files,
            &mut sibling_stems,
            &mut BTreeSet::new(),
            &mut on_error,
        );
    }
    let sibling_stems = sibling_stems
        .into_iter()
        .map(|(parent, stems)| (parent, stems.into_iter().collect()))
        .collect();
    ModuleFsSnapshot::new(db, existing_files, sibling_stems)
}

fn collect_module_fs_snapshot(
    dir: &Path,
    existing_files: &mut BTreeSet<PathBuf>,
    sibling_stems: &mut BTreeMap<PathBuf, BTreeSet<String>>,
    ancestors: &mut BTreeSet<PathBuf>,
    on_error: &mut impl FnMut(&Path, std::io::Error),
) {
    // Preserve distinct logical import paths through directory symlinks while
    // refusing to revisit a physical ancestor. A global visited set would make
    // an otherwise valid alias disappear depending on directory iteration order.
    let identity = match fs::canonicalize(dir) {
        Ok(identity) => identity,
        Err(err) => return on_error(dir, err),
    };
    if !ancestors.insert(identity.clone()) {
        return;
    }
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(err) => {
            ancestors.remove(&identity);
            return on_error(dir, err);
        }
    };
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(err) => {
                on_error(dir, err);
                continue;
            }
        };
        let path = entry.path();
        let metadata = fs::metadata(&path).map_err(|err| on_error(&path, err)).ok();
        if path.extension().and_then(|extension| extension.to_str()) == Some("sol") {
            if metadata.as_ref().is_some_and(fs::Metadata::is_file) {
                existing_files.insert(path.clone());
            }
            if let Some(stem) = path.file_stem().and_then(|stem| stem.to_str()) {
                sibling_stems
                    .entry(dir.to_path_buf())
                    .or_default()
                    .insert(stem.to_owned());
            }
        }
        if metadata.is_some_and(|metadata| metadata.is_dir()) {
            collect_module_fs_snapshot(&path, existing_files, sibling_stems, ancestors, on_error);
        }
    }
    ancestors.remove(&identity);
}

/// Converts a possibly relative path to a lexically normalized absolute path
/// without resolving symlinks.
pub(crate) fn absolutize(path: &Path) -> std::io::Result<PathBuf> {
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir()?.join(path)
    };
    Ok(normalize_lexically(&absolute))
}

fn normalize_lexically(path: &Path) -> PathBuf {
    let mut normalized = PathBuf::new();
    for component in path.components() {
        match component {
            Component::Prefix(_) | Component::RootDir | Component::Normal(_) => {
                normalized.push(component.as_os_str());
            }
            Component::CurDir => {}
            Component::ParentDir => match normalized.components().next_back() {
                Some(Component::Normal(_)) => {
                    normalized.pop();
                }
                Some(Component::ParentDir) | None => normalized.push(".."),
                Some(Component::Prefix(_) | Component::RootDir | Component::CurDir) => {}
            },
        }
    }
    normalized
}

/// Returns the repository root derived from the driver crate location.
fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("driver crate lives under <repo>/crates/driver")
        .to_path_buf()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn module_discovery_preserves_aliases_but_stops_directory_cycles() {
        use std::os::unix::fs::symlink;
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = env::temp_dir().join(format!(
            "solcore-module-links-{}-{nonce}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("lib")).unwrap();
        fs::write(root.join("main.sol"), "").unwrap();
        fs::write(root.join("lib/leaf.sol"), "").unwrap();
        symlink(".", root.join("a")).unwrap();
        symlink(".", root.join("b")).unwrap();
        symlink("..", root.join("lib/parent")).unwrap();
        symlink("lib", root.join("alias")).unwrap();
        symlink("main.sol", root.join("file.sol")).unwrap();

        let mut files = BTreeSet::new();
        let mut siblings = BTreeMap::new();
        let mut ancestors = BTreeSet::new();
        collect_module_fs_snapshot(
            &root,
            &mut files,
            &mut siblings,
            &mut ancestors,
            &mut |path, err| panic!("{}: {err}", path.display()),
        );
        assert_eq!(
            files,
            ["main.sol", "file.sol", "lib/leaf.sol", "alias/leaf.sol"]
                .map(|path| root.join(path))
                .into_iter()
                .collect()
        );
        assert_eq!(
            siblings[&root.join("alias")],
            BTreeSet::from(["leaf".to_owned()])
        );
        assert!(ancestors.is_empty());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn lexical_normalization_removes_dot_and_parent_components() {
        let normalized = normalize_lexically(Path::new("alpha/./beta/../gamma/main.sol"));
        assert_eq!(normalized, PathBuf::from("alpha/gamma/main.sol"));
    }

    #[test]
    fn configured_std_root_must_be_an_existing_directory() {
        let missing =
            env::temp_dir().join(format!("solcore-missing-std-root-{}", std::process::id()));

        let error = validate_configured_std_root(missing.clone(), "--std-root")
            .expect_err("missing std root should be rejected");

        assert!(error.contains("does not exist"), "{error}");
        assert!(error.contains(&missing.display().to_string()), "{error}");
        assert!(error.contains("--std-root DIR"), "{error}");
        assert!(error.contains("SOLCORE_STD"), "{error}");
    }

    #[test]
    fn file_next_to_executable_does_not_shadow_a_valid_std_directory() {
        let root = env::temp_dir().join(format!("solcore-default-std-root-{}", std::process::id()));
        let exe_candidate = root.join("bin-std");
        let checkout_candidate = root.join("checkout-std");
        fs::create_dir_all(&checkout_candidate).expect("create checkout std directory");
        fs::write(&exe_candidate, "not a directory").expect("write executable-adjacent file");

        let resolved = resolve_default_std_root(Some(exe_candidate), checkout_candidate.clone())
            .expect("valid directory fallback should be selected");

        assert_eq!(resolved, checkout_candidate);
        let _ = fs::remove_dir_all(root);
    }

    #[test]
    fn missing_default_std_roots_list_every_probe_and_remedy() {
        let root = env::temp_dir().join(format!(
            "solcore-missing-default-std-{}",
            std::process::id()
        ));
        let exe_candidate = root.join("bin-std");
        let checkout_candidate = root.join("checkout-std");

        let error =
            resolve_default_std_root(Some(exe_candidate.clone()), checkout_candidate.clone())
                .expect_err("missing defaults should be rejected");

        assert!(
            error.contains(&exe_candidate.display().to_string()),
            "{error}"
        );
        assert!(
            error.contains(&checkout_candidate.display().to_string()),
            "{error}"
        );
        assert!(error.contains("--std-root DIR"), "{error}");
        assert!(error.contains("SOLCORE_STD"), "{error}");
    }
}
