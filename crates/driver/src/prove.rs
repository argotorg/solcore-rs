use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus},
};

use serde_json::{Value, value::RawValue};

use crate::{
    args::{Args, ProveArgs},
    manifest::{Manifest, Package},
    paths::absolutize,
};

pub(crate) struct ProofBuild {
    dir: PathBuf,
    no_build: bool,
}

/// The copy of `<std_root>/proofs` in a project's `.solcore`, required as the Lake package
/// `StdProofs`: it holds std's loader `Sol.Std` and std's laws.
const STD_PROOFS: &str = "StdProofs";

/// The entries of `<std_root>/proofs` that are not copied: Lake's and the driver's output, and
/// `StdProofsTest`, which tests std's tools over its own documents (left out until it moves out
/// of std/proofs).
const STD_PROOFS_LEFT_OUT: [&str; 4] = [".lake", ".solcore", "lake-manifest.json", "StdProofsTest"];

/// The copy's own entries, which the copy never touches: its build, its generated loader
/// (written after the copy) and its Lake manifest.
const STD_PROOFS_OWN: [&str; 3] = [".lake", ".solcore", "lake-manifest.json"];

/// What `solcore prove` compiles before it writes the proofs' generated files.
pub(crate) enum ProveTarget {
    Program(Box<Args>, ProofBuild),
    /// std's document alone, from std's root.
    Std(PathBuf, ProofBuild),
}

impl ProofBuild {
    pub(crate) fn configure(options: ProveArgs) -> Result<ProveTarget, String> {
        let manifest = Manifest::load(options.manifest_path.as_deref())?;
        let build = Self {
            dir: manifest.proof_dir,
            no_build: options.no_build,
        };
        match manifest.package {
            Package::Main { entry, libraries } => {
                validate_library_names(libraries.iter().map(|(name, _)| name.as_str()))?;
                let args = Args::for_prove(entry, options.std_root, libraries)?;
                Ok(ProveTarget::Program(Box::new(args), build))
            }
            Package::Std { root } => {
                // `--std-root` stands in for the manifest's directory, as for a program.
                let root = match options.std_root {
                    Some(path) => absolutize(&path)
                        .map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))?,
                    None => root,
                };
                if !root.is_dir() {
                    return Err(format!("std root `{}` is not a directory", root.display()));
                }
                Ok(ProveTarget::Std(root, build))
            }
        }
    }

    /// Write std's document and loader for std's own proofs, then build them.
    pub(crate) fn run_std(&self, std_root: &Path) -> Result<i32, String> {
        let args = Args::for_std_prove(std_root.to_owned());
        let document = crate::emit::sail_std_document(std_root, &args)?;
        let written = generate(&self.dir, vec![document], false)?;
        eprintln!("solcore prove: {written} files written");
        if self.no_build {
            return Ok(0);
        }
        self.lake_build()
    }

    /// Write a project's documents and loaders, copy `<std_root>/proofs` into the project as
    /// `StdProofs` with std's loader, check the project's toolchain and lakefile, then build.
    ///
    /// The project gets no std loader of its own: its loaders' `import Sol.Std` is the copy's,
    /// and each loader checks the hash of the std it was written against.
    pub(crate) fn run(
        &self,
        documents: Vec<specialize::SailDocument>,
        std_root: &Path,
    ) -> Result<i32, String> {
        let source = std_root.join("proofs");
        if !source.is_dir() {
            return Err(format!(
                "std root `{}` has no proofs directory `{}`, from which `solcore prove` copies std's laws",
                std_root.display(),
                source.display()
            ));
        }
        let (std, documents): (Vec<_>, Vec<_>) =
            documents.into_iter().partition(|doc| doc.library == "std");
        let modules: Vec<_> = documents
            .iter()
            .map(|doc| format!("Sol.{}", module_segment(&doc.library)))
            .collect();

        // The copy comes after the project's own files, whose pruning keeps it.
        let mut written = generate(&self.dir, documents, true)?;
        let copy = self.dir.join(".solcore").join(STD_PROOFS);
        written += copy_std_proofs(&source, &copy).map_err(|err| {
            format!(
                "failed to copy std's proofs `{}` to `{}`: {err}",
                source.display(),
                copy.display()
            )
        })?;
        written += generate(&copy, std, false)?;
        eprintln!("solcore prove: {written} files written");

        check_toolchain(&copy, &self.dir)?;
        check_lakefile(&self.dir, &modules)?;
        if self.no_build {
            return Ok(0);
        }
        self.lake_build()
    }

    fn lake_build(&self) -> Result<i32, String> {
        lakefile(&self.dir)?;
        let status = Command::new("lake")
            .arg("build")
            .current_dir(&self.dir)
            .status();
        match status {
            Ok(status) => Ok(exit_code(status)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                Err("could not find `lake` on PATH".to_owned())
            }
            Err(err) => Err(format!(
                "failed to run `lake build` in `{}`: {err}",
                self.dir.display()
            )),
        }
    }
}

/// Write `documents` and their loaders to `proof_dir`'s `.solcore/Sol`.
fn generate(
    proof_dir: &Path,
    documents: Vec<specialize::SailDocument>,
    keep_std_proofs: bool,
) -> Result<usize, String> {
    let generated_dir = proof_dir.join(".solcore");
    sync_generated_files(&generated_dir, documents, keep_std_proofs).map_err(|err| {
        format!(
            "failed to update generated proofs in `{}`: {err}",
            generated_dir.display()
        )
    })
}

/// The lakefile Lake reads in `dir`: `lakefile.lean` when both are present.
fn lakefile(dir: &Path) -> Result<PathBuf, String> {
    ["lakefile.lean", "lakefile.toml"]
        .into_iter()
        .map(|file| dir.join(file))
        .find(|path| path.is_file())
        .ok_or_else(|| {
            format!(
                "no lakefile found in `{}` (expected lakefile.toml or lakefile.lean)",
                dir.display()
            )
        })
}

/// Lake builds the copy with the project's toolchain, so std's proofs must have been written
/// for it.
fn check_toolchain(copy: &Path, proof_dir: &Path) -> Result<(), String> {
    let read = |path: &Path| {
        fs::read_to_string(path)
            .map(|text| text.trim().to_owned())
            .map_err(|err| format!("failed to read `{}`: {err}", path.display()))
    };
    let std_file = copy.join("lean-toolchain");
    let project_file = proof_dir.join("lean-toolchain");
    let std = read(&std_file)?;
    let project = read(&project_file)?;
    if std != project {
        return Err(format!(
            "std's proofs `{}` use Lean toolchain `{std}`, but the project's `{}` is `{project}`: set the project's lean-toolchain to `{std}`",
            std_file.display(),
            project_file.display()
        ));
    }
    Ok(())
}

/// Each generated loader must belong to the project's `Sol` library. Both the project and
/// `StdProofs` have a library `Sol`, and Lake gives a module to the first library whose globs
/// match it, so each library globs exactly its own modules (`StdProofs`'s `Sol.Std` alone).
///
/// The check is a text search, not a parse: the lakefile names a module where the module's
/// name stands alone (not inside a longer name such as `Sol.MainX` or `Sol.Main.Extra`). So a
/// name in a comment or in another library's globs also counts, a glob that covers the module
/// without naming it (`Sol.+`) does not, and a glob that also covers `Sol.Std` is not seen.
fn check_lakefile(proof_dir: &Path, modules: &[String]) -> Result<(), String> {
    let path = lakefile(proof_dir)?;
    let text = fs::read_to_string(&path)
        .map_err(|err| format!("failed to read `{}`: {err}", path.display()))?;
    let missing: Vec<_> = modules
        .iter()
        .filter(|module| !names_module(&text, module))
        .map(|module| format!("`{module}`"))
        .collect();
    if missing.is_empty() {
        return Ok(());
    }
    let globs = if path.extension().is_some_and(|ext| ext == "lean") {
        let globs: Vec<_> = modules.iter().map(|m| format!(".one `{m}")).collect();
        format!("globs := #[{}]", globs.join(", "))
    } else {
        let globs: Vec<_> = modules.iter().map(|m| format!("\"{m}\"")).collect();
        format!("globs = [{}]", globs.join(", "))
    };
    Err(format!(
        "`{}` does not name the generated module{} {}: list each generated module in the `Sol` library's globs, as `{globs}`",
        path.display(),
        if missing.len() == 1 { "" } else { "s" },
        missing.join(", ")
    ))
}

fn names_module(text: &str, module: &str) -> bool {
    let continues = |ch: char| ch == '.' || ch == '_' || ch.is_alphanumeric();
    text.match_indices(module).any(|(start, _)| {
        !text[..start].chars().next_back().is_some_and(continues)
            && !text[start + module.len()..]
                .chars()
                .next()
                .is_some_and(continues)
    })
}

/// Make `copy` a copy of std's proofs `source`, writing only the files whose bytes changed.
fn copy_std_proofs(source: &Path, copy: &Path) -> io::Result<usize> {
    ensure_generated_dir(copy)?;
    copy_dir(source, copy, true)
}

fn copy_dir(source: &Path, target: &Path, top: bool) -> io::Result<usize> {
    // Each entry to copy, and whether it is a directory.
    let mut entries = BTreeMap::new();
    for entry in fs::read_dir(source)? {
        let entry = entry?;
        let name = entry.file_name();
        if top && STD_PROOFS_LEFT_OUT.iter().any(|left| name == *left) {
            continue;
        }
        let kind = entry.file_type()?;
        if !kind.is_dir() && !kind.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "`{}` is neither a file nor a directory",
                    entry.path().display()
                ),
            ));
        }
        entries.insert(name, kind.is_dir());
    }
    prune(target, |name, kind| {
        (top && STD_PROOFS_OWN.iter().any(|own| name == *own))
            || entries
                .get(name)
                .is_some_and(|&dir| if dir { kind.is_dir() } else { kind.is_file() })
    })?;

    let mut written = 0;
    for (name, &dir) in &entries {
        let (from, to) = (source.join(name), target.join(name));
        if dir {
            ensure_generated_dir(&to)?;
            written += copy_dir(&from, &to, false)?;
            continue;
        }
        let content = fs::read(&from)?;
        let changed = match fs::read(&to) {
            Ok(bytes) => bytes != content,
            Err(err) if err.kind() == io::ErrorKind::NotFound => true,
            Err(err) => return Err(err),
        };
        if changed {
            persist(target, &to, &content)?;
            written += 1;
        }
    }
    Ok(written)
}

/// Replace `path` in `dir` by `content` at once.
fn persist(dir: &Path, path: &Path, content: &[u8]) -> io::Result<()> {
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    temp.write_all(content)?;
    temp.persist(path)?;
    Ok(())
}

fn exit_code(status: ExitStatus) -> i32 {
    if let Some(code) = status.code() {
        return code;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return 128 + signal;
        }
    }
    1
}

fn module_segment(library: &str) -> String {
    let mut chars = library.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}

fn validate_library_names<'a>(names: impl Iterator<Item = &'a str>) -> Result<(), String> {
    let mut modules = BTreeMap::new();
    for library in ["main", "std"].into_iter().chain(names) {
        let name = module_segment(library);
        let mut chars = name.chars();
        if !chars.next().is_some_and(is_lean_id_first) || !chars.all(is_lean_id_rest) {
            return Err(format!(
                "library name `{library}` does not give a Lean identifier"
            ));
        }
        if let Some(other) = modules.insert(name.clone(), library) {
            return Err(format!(
                "libraries `{other}` and `{library}` both map to Lean module `Sol.{name}`"
            ));
        }
    }
    Ok(())
}

// Lean's unescaped identifier characters, from Init.Meta.Defs (isIdFirst and isIdRest).
fn is_lean_id_first(ch: char) -> bool {
    ch.is_ascii_alphabetic()
        || ch == '_'
        || matches!(ch as u32,
        0x3b1..=0x3ba | 0x3bc..=0x3c9 | 0x391..=0x39f | 0x3a1..=0x3a2 | 0x3a4..=0x3a9
        | 0x3ca..=0x3fb | 0x1f00..=0x1ffe | 0x2100..=0x214f | 0x1d49c..=0x1d59f
        | 0xc0..=0xd6 | 0xd8..=0xf6 | 0xf8..=0xff | 0x100..=0x17f)
}

fn is_lean_id_rest(ch: char) -> bool {
    is_lean_id_first(ch)
        || ch.is_ascii_digit()
        || matches!(ch, '\'' | '!' | '?')
        || matches!(ch as u32, 0x2080..=0x2089 | 0x2090..=0x209c | 0x1d62..=0x1d6a | 0x2c7c)
}

fn lean_loader(doc: &specialize::SailDocument, json: &str, segment: &str) -> io::Result<String> {
    // Read the dependency metadata without deserializing the program trees.
    let header: BTreeMap<&str, &RawValue> = serde_json::from_str(&doc.text)?;
    let format = header
        .get("format")
        .and_then(|value| serde_json::from_str::<String>(value.get()).ok());
    if format.as_deref() != Some(specialize::SailDocument::FORMAT) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "expected SAIL document format {} in {json}",
                specialize::SailDocument::FORMAT
            ),
        ));
    }
    let depends = header.get("depends").ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{json} has no `depends` field"),
        )
    })?;
    let dependencies: Vec<Value> = serde_json::from_str(depends.get())?;
    let mut loader = String::from("import Solcore.Prove.Project.Load\n");
    let dependency = match dependencies.as_slice() {
        [] => None,
        [dependency] => Some(dependency["library"].as_str().ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{json} has an invalid dependency name"),
            )
        })?),
        _ => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "{json} has {} dependencies, but the Lean loader takes at most one dependency",
                    dependencies.len()
                ),
            ));
        }
    };
    if let Some(dependency) = dependency {
        loader.push_str(&format!("import Sol.{}\n", module_segment(dependency)));
    }
    loader.push_str(&format!(
        "\nsolcore_load_project Sol.{segment} from \"{json}\" hash \"{}\"\n",
        doc.hash
    ));
    Ok(loader)
}

/// Write `documents` and their loaders to `dir/Sol` and remove everything else in `dir`, except
/// the copy of std's proofs when `keep_std_proofs` holds.
fn sync_generated_files(
    dir: &Path,
    documents: Vec<specialize::SailDocument>,
    keep_std_proofs: bool,
) -> io::Result<usize> {
    let mut files = Vec::with_capacity(documents.len() * 2);
    for doc in documents {
        let segment = module_segment(&doc.library);
        let json = format!("{}.sail.json", doc.library);
        let loader = lean_loader(&doc, &json, &segment)?;
        files.extend([(json, doc.text), (format!("{segment}.lean"), loader)]);
    }
    let expected: BTreeSet<_> = files.iter().map(|(file, _)| OsStr::new(file)).collect();
    let mut retained = BTreeSet::new();

    fs::create_dir_all(dir.parent().expect("generated directory has a parent"))?;
    ensure_generated_dir(dir)?;
    prune(dir, |name, kind| {
        kind.is_dir() && (name == "Sol" || (keep_std_proofs && name == STD_PROOFS))
    })?;
    let sol = dir.join("Sol");
    ensure_generated_dir(&sol)?;
    prune(&sol, |name, kind| {
        let keep = kind.is_file() && expected.contains(name);
        if keep {
            retained.insert(name.to_os_string());
        }
        keep
    })?;

    let mut written = 0;
    for (file, content) in &files {
        let file = OsStr::new(file);
        let path = sol.join(file);
        let changed = match fs::read(&path) {
            Ok(bytes) => {
                // A case-insensitive filesystem can identify distinct library names as one file.
                if !retained.contains(file)
                    && !fs::read_dir(&sol)?
                        .any(|entry| entry.is_ok_and(|entry| entry.file_name() == file))
                {
                    return Err(io::Error::new(
                        io::ErrorKind::AlreadyExists,
                        format!("`{}` aliases another generated file", path.display()),
                    ));
                }
                bytes != content.as_bytes()
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => true,
            Err(err) => return Err(err),
        };
        if changed {
            persist(&sol, &path, content.as_bytes())?;
            written += 1;
        }
    }
    Ok(written)
}

fn ensure_generated_dir(dir: &Path) -> io::Result<()> {
    match fs::create_dir(dir) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
            if fs::symlink_metadata(dir)?.is_dir() {
                Ok(())
            } else {
                Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    format!("expected a generated directory at `{}`", dir.display()),
                ))
            }
        }
        Err(err) => Err(err),
    }
}

fn prune(dir: &Path, mut keep: impl FnMut(&OsStr, fs::FileType) -> bool) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if keep(&entry.file_name(), kind) {
            continue;
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::FileTypeExt;
            if kind.is_symlink_dir() {
                fs::remove_dir(entry.path())?;
                continue;
            }
        }
        if kind.is_dir() {
            fs::remove_dir_all(entry.path())?;
        } else {
            fs::remove_file(entry.path())?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loader_rejects_the_previous_document_format() {
        let doc = specialize::SailDocument {
            library: "main".into(),
            text: serde_json::json!({
                "format": concat!("solcore.", "k/1"),
                "depends": [],
            })
            .to_string(),
            hash: String::new(),
            written: 0,
            without_body: 0,
            refused: Vec::new(),
        };
        let error = lean_loader(&doc, "main.sail.json", "Main").unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("solcore.sail/1"));
    }

    #[test]
    fn std_loader_loads_std_and_checks_no_shipped_std() {
        let doc = specialize::SailDocument {
            library: "std".into(),
            text: serde_json::json!({
                "format": specialize::SailDocument::FORMAT,
                "depends": [],
            })
            .to_string(),
            hash: "ab12".into(),
            written: 0,
            without_body: 0,
            refused: Vec::new(),
        };
        assert_eq!(
            lean_loader(&doc, "std.sail.json", "Std").unwrap(),
            "import Solcore.Prove.Project.Load\n\nsolcore_load_project Sol.Std from \"std.sail.json\" hash \"ab12\"\n"
        );
    }

    #[test]
    fn lakefile_names_a_module_only_as_a_whole_name() {
        for text in [
            "globs = [\"Sol.Main\"]",
            "globs = ['Sol.Extra', 'Sol.Main']",
            "globs := #[.one `Sol.Main]",
            "-- Sol.Main\n",
            "Sol.Main",
        ] {
            assert!(names_module(text, "Sol.Main"), "{text}");
        }
        for text in [
            "globs = [\"Sol.+\"]",
            "globs = [\"Sol.MainX\"]",
            "globs = [\"Sol.Main.Extra\"]",
            "globs = [\"Sol.Main_\"]",
            "globs = [\"Lib.Sol.Main\"]",
            "globs = [\"MySol.Main\"]",
        ] {
            assert!(!names_module(text, "Sol.Main"), "{text}");
        }
    }

    #[test]
    fn lakefile_check_names_the_missing_modules_and_the_globs() {
        let dir = tempfile::tempdir().unwrap();
        let modules = ["Sol.Extra".to_owned(), "Sol.Main".to_owned()];
        let error = check_lakefile(dir.path(), &modules).unwrap_err();
        assert!(error.contains("no lakefile found"), "{error}");

        fs::write(dir.path().join("lakefile.toml"), "globs = [\"Sol.Main\"]\n").unwrap();
        let error = check_lakefile(dir.path(), &modules).unwrap_err();
        assert!(
            error.ends_with(
                "lakefile.toml` does not name the generated module `Sol.Extra`: list each generated module in the `Sol` library's globs, as `globs = [\"Sol.Extra\", \"Sol.Main\"]`"
            ),
            "{error}"
        );
        check_lakefile(dir.path(), &modules[1..]).unwrap();

        // Lake reads lakefile.lean when both are present.
        fs::write(dir.path().join("lakefile.lean"), "import Lake\n").unwrap();
        let error = check_lakefile(dir.path(), &modules).unwrap_err();
        assert!(
            error.ends_with(
                "lakefile.lean` does not name the generated modules `Sol.Extra`, `Sol.Main`: list each generated module in the `Sol` library's globs, as `globs := #[.one `Sol.Extra, .one `Sol.Main]`"
            ),
            "{error}"
        );
    }

    #[test]
    fn toolchain_check_names_both_toolchains() {
        let dir = tempfile::tempdir().unwrap();
        let (copy, project) = (dir.path().join("copy"), dir.path().join("project"));
        fs::create_dir(&copy).unwrap();
        fs::create_dir(&project).unwrap();
        fs::write(copy.join("lean-toolchain"), "leanprover/lean4:v4.33.1\n").unwrap();
        let error = check_toolchain(&copy, &project).unwrap_err();
        assert!(error.contains("project/lean-toolchain"), "{error}");

        fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.33.1").unwrap();
        check_toolchain(&copy, &project).unwrap();

        fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.0.0\n").unwrap();
        let error = check_toolchain(&copy, &project).unwrap_err();
        for part in [
            "copy/lean-toolchain` use Lean toolchain `leanprover/lean4:v4.33.1`",
            "project/lean-toolchain` is `leanprover/lean4:v4.0.0`",
        ] {
            assert!(error.contains(part), "{error}");
        }
    }

    #[test]
    fn std_proofs_copy_writes_changed_files_and_keeps_its_own_build() {
        let dir = tempfile::tempdir().unwrap();
        let (source, copy) = (dir.path().join("proofs"), dir.path().join("StdProofs"));
        let write = |path: PathBuf, text: &str| {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        for (file, text) in [
            ("lakefile.lean", "import Lake\n"),
            ("StdProofs/Law.lean", "theorem law : True := trivial\n"),
            ("StdProofs/ABI/Encode.lean", "-- encode\n"),
            (".lake/build/trace", "source build"),
            (".solcore/Sol/Std.lean", "source loader"),
            ("lake-manifest.json", "{}"),
            ("StdProofsTest/fixtures/main.sail.json", "{}"),
        ] {
            write(source.join(file), text);
        }
        let names = |dir: &Path| {
            let mut names: Vec<_> = fs::read_dir(dir)
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort();
            names
        };

        assert_eq!(copy_std_proofs(&source, &copy).unwrap(), 3);
        assert_eq!(names(&copy), ["StdProofs", "lakefile.lean"]);
        assert_eq!(
            fs::read_to_string(copy.join("StdProofs/ABI/Encode.lean")).unwrap(),
            "-- encode\n"
        );
        assert_eq!(copy_std_proofs(&source, &copy).unwrap(), 0);

        // The copy's own build and manifest stay; what left the source leaves the copy.
        write(copy.join(".lake/build/trace"), "copy build");
        write(copy.join(".solcore/Sol/Std.lean"), "copy loader");
        write(copy.join("lake-manifest.json"), "copy manifest");
        write(copy.join("StdProofsTest/Main.lean"), "stale");
        write(copy.join("StdProofs/ABI.lean"), "stale");
        fs::remove_dir_all(source.join("StdProofs/ABI")).unwrap();
        write(source.join("StdProofs/ABI.lean"), "-- ABI\n");
        write(
            source.join("StdProofs/Law.lean"),
            "theorem law' : True := trivial\n",
        );
        assert_eq!(copy_std_proofs(&source, &copy).unwrap(), 2);
        assert_eq!(
            names(&copy),
            [
                ".lake",
                ".solcore",
                "StdProofs",
                "lake-manifest.json",
                "lakefile.lean"
            ]
        );
        assert_eq!(names(&copy.join("StdProofs")), ["ABI.lean", "Law.lean"]);
        assert_eq!(
            fs::read_to_string(copy.join("StdProofs/ABI.lean")).unwrap(),
            "-- ABI\n"
        );
        assert_eq!(
            fs::read_to_string(copy.join(".lake/build/trace")).unwrap(),
            "copy build"
        );
        assert_eq!(
            fs::read_to_string(copy.join(".solcore/Sol/Std.lean")).unwrap(),
            "copy loader"
        );
    }
}
