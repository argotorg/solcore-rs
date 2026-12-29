use std::{
    collections::BTreeSet,
    fs,
    io::{self, Write},
    path::{Component, Path, PathBuf},
};

use crate::args::ProjectCommand;

macro_rules! template_file {
    ($path:literal) => {
        (
            $path,
            include_bytes!(concat!("../../../examples/template/", $path)),
        )
    };
}

const FILES: &[(&str, &[u8])] = &[
    template_file!(".gitignore"),
    template_file!("README.md"),
    template_file!("solcore.toml"),
    template_file!("src/main.sol"),
    template_file!("proofs/lakefile.lean"),
    template_file!("proofs/lean-toolchain"),
    template_file!("proofs/Main.lean"),
    template_file!("proofs/Main/.gitkeep"),
];

/// Creating `missing` in `missing/../project` can expose files that were invisible
/// during the conflict check. Keep `..` after existing directories, which may be links.
fn project_dir(path: &Path) -> io::Result<PathBuf> {
    let mut dir = PathBuf::new();
    for part in path.components() {
        if part == Component::ParentDir && dir.file_name().is_some() && !dir.try_exists()? {
            dir.pop();
        } else {
            dir.push(part);
        }
    }
    if dir.as_os_str().is_empty() {
        dir.push(".");
    }
    Ok(dir)
}

pub(crate) fn create(command: ProjectCommand, path: &Path) -> Result<(), String> {
    let root = project_dir(path)
        .map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))?;
    match command {
        ProjectCommand::New => {
            if let Some(parent) = root.parent() {
                create_dirs(parent)?;
            }
            fs::create_dir(&root).map_err(|err| {
                if err.kind() == io::ErrorKind::AlreadyExists {
                    format!("path `{}` already exists", root.display())
                } else {
                    format!("failed to create directory `{}`: {err}", root.display())
                }
            })?;
        }
        ProjectCommand::Init => check_conflicts(&root)?,
    }

    for &(name, bytes) in FILES {
        let path = root.join(name);
        create_dirs(path.parent().unwrap())?;
        fs::File::create_new(&path)
            .and_then(|mut file| file.write_all(bytes))
            .map_err(|err| format!("failed to write `{}`: {err}", path.display()))?;
    }
    eprintln!(
        "solcore {}: created project in `{}`",
        command.name(),
        root.display()
    );
    eprintln!("Run `solcore prove` in the project directory to check the example.");
    eprintln!("Edit `src/main.sol` and `proofs/Main.lean`, then run `solcore prove` again.");
    Ok(())
}

fn create_dirs(path: &Path) -> Result<(), String> {
    fs::create_dir_all(path)
        .map_err(|err| format!("failed to create directory `{}`: {err}", path.display()))
}

/// Check every destination before creating even a directory. A link in the
/// template's path could send writes outside the project.
fn check_conflicts(root: &Path) -> Result<(), String> {
    match root.metadata() {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => {
            return Err(format!(
                "project path `{}` is not a directory",
                root.display()
            ));
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(format!("failed to inspect `{}`: {err}", root.display())),
    }

    let mut conflicts = BTreeSet::new();
    for &(name, _) in FILES {
        let file = root.join(name);
        let mut path = root.to_owned();
        for part in Path::new(name) {
            path.push(part);
            match path.symlink_metadata() {
                Ok(meta) if path != file && meta.is_dir() => {}
                Ok(_) => {
                    conflicts.insert(format!("`{}`", path.display()));
                    break;
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => break,
                Err(err) => return Err(format!("failed to inspect `{}`: {err}", path.display())),
            }
        }
    }
    if conflicts.is_empty() {
        return Ok(());
    }
    Err(format!(
        "cannot initialize project without replacing {}",
        conflicts.into_iter().collect::<Vec<_>>().join(", ")
    ))
}
