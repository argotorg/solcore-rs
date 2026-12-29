use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
};

use serde_json::{Value, value::RawValue};

use crate::{
    args::{Args, ProveArgs, check_distinct_library_names, check_library_name},
    manifest::{Manifest, Package},
    paths::absolutize,
};

pub(crate) struct ProofBuild {
    dir: PathBuf,
    no_build: bool,
}

/// The copy of `<std_root>/proofs` in a project's `.solcore`, required as the Lake package
/// `StdProofs`: it holds std's loader `SolStd.Std` and std's laws.
const STD_PROOFS: &str = "StdProofs";

/// The module root of std's loader `SolStd.Std`, which loads std as the namespace `Sol.Std`.
/// A project's loaders are under `Sol`. Lean finds a module root in the first `LEAN_PATH` entry
/// that has it, so a root shared by the project's package and the copy would hide one of them
/// from `lake env lean`.
const STD_ROOT: &str = "SolStd";

/// What one `.solcore` directory holds.
#[derive(Clone, Copy)]
enum Generated {
    /// A project's documents and loaders in `Sol`, beside the copy `StdProofs`.
    Project,
    /// std's document and loader in `SolStd`: std's own package, or a project's copy.
    Std,
}

impl Generated {
    fn root(self) -> &'static str {
        match self {
            Generated::Project => "Sol",
            Generated::Std => STD_ROOT,
        }
    }

    /// The entries of `.solcore` that stay: the generated directory, and a project's copy.
    fn keeps(self, name: &OsStr, kind: fs::FileType) -> bool {
        kind.is_dir()
            && (name == self.root() || matches!(self, Generated::Project) && name == STD_PROOFS)
    }
}

/// The source copy skips Lake's output and the generated loader. The driver writes
/// the project's loader and copies a missing build separately.
const STD_PROOFS_OUTPUT: [&str; 3] = [".lake", ".solcore", "lake-manifest.json"];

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
                for (name, _) in &libraries {
                    check_library_name(name, "under `[libraries]`")?;
                }
                check_distinct_library_names(
                    libraries.iter().map(|(name, _)| name.as_str()),
                    "under `[libraries]`",
                )?;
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

    /// Write std's document and loader for std's own proofs, then build and check them.
    pub(crate) fn run_std(&self, std_root: &Path) -> Result<i32, String> {
        let args = Args::for_std_prove(std_root.to_owned());
        let document = crate::emit::sail_std_document(std_root, &args)?;
        let written = generate(&self.dir, vec![document], Generated::Std)?;
        eprintln!("solcore prove: {written} files written");
        self.check(Generated::Std, std_root)
    }

    /// Write a project's documents and loaders, copy `<std_root>/proofs` into the project as
    /// `StdProofs` with std's loader, check the project's toolchain, then build and check the proofs.
    ///
    /// The project gets no std loader of its own: its loaders' `import SolStd.Std` is the
    /// copy's, and each loader checks the hash of the std it was written against.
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

        // The copy comes after the project's own files, whose pruning keeps it.
        let mut written = generate(&self.dir, documents, Generated::Project)?;
        let copy = self.dir.join(".solcore").join(STD_PROOFS);
        written += copy_std_proofs(&source, &copy).map_err(|err| {
            format!(
                "failed to copy std's proofs `{}` to `{}`: {err}",
                source.display(),
                copy.display()
            )
        })?;
        written += generate(&copy, std, Generated::Std)?;
        eprintln!("solcore prove: {written} files written");

        check_toolchain(&copy, &self.dir)?;
        let build = source.join(".lake/build");
        match seed_std_build(&build, &copy) {
            Ok(true) => eprintln!(
                "solcore prove: copied std's built proofs from `{}`",
                build.display()
            ),
            Ok(false) => {}
            Err(err) => eprintln!(
                "solcore prove: could not copy std's built proofs from `{}`: {err}. Lake can build them from source.",
                build.display()
            ),
        }
        self.check(Generated::Project, std_root)
    }

    /// Find the Lean library beside std, even when the project has a copy of std's proofs.
    fn check(&self, generated: Generated, std_root: &Path) -> Result<i32, String> {
        if self.no_build {
            eprintln!("solcore prove: nothing was checked (--no-build)");
            return Ok(0);
        }
        if !["lakefile.toml", "lakefile.lean"]
            .iter()
            .any(|file| self.dir.join(file).is_file())
        {
            return Err(format!(
                "no lakefile found in `{}` (expected lakefile.toml or lakefile.lean)",
                self.dir.display()
            ));
        }
        let lean = fs::canonicalize(std_root)
            .map_err(|err| format!("failed to resolve `{}`: {err}", std_root.display()))?
            .with_file_name("lean");
        let lakefile = lean.join("lakefile.lean");
        if !lakefile.is_file() {
            return Err(format!(
                "missing Lean library (expected `{}`)",
                lakefile.display()
            ));
        }
        let lean = fs::canonicalize(&lean)
            .map_err(|err| format!("failed to resolve `{}`: {err}", lean.display()))?;
        let mut resolve = self.lake(&lean);
        resolve.arg("resolve-deps");
        // The compiled lakefile retains the value of SOLCORE_LEAN read by run_io.
        if !self.dir.join("lake-manifest.json").is_file() {
            resolve.arg("-R");
        }
        let status = resolve.status().map_err(|err| self.lake_error(err))?;
        if !status.success() {
            return Err(format!(
                "`lake resolve-deps` in `{}` failed",
                self.dir.display()
            ));
        }
        let resolved = self.resolved_solcore_lean()?;
        if resolved != lean {
            return Err(format!(
                "`{}` names {SOLCORE_LEAN_PACKAGE} at `{}`, but SOLCORE_LEAN for this build is `{}`. Remove the manifest and rerun `solcore prove`",
                self.dir.join("lake-manifest.json").display(),
                resolved.display(),
                lean.display()
            ));
        }
        eprintln!("solcore prove: Lean library at {}", lean.display());
        self.lake_build(generated, &lean)
    }

    /// The project and its copy of StdProofs both need the absolute library path.
    fn lake(&self, lean: &Path) -> Command {
        let mut cmd = Command::new("lake");
        cmd.current_dir(&self.dir).env("SOLCORE_LEAN", lean);
        cmd
    }

    /// Read the actual package directory. Lake may keep an old manifest entry.
    fn resolved_solcore_lean(&self) -> Result<PathBuf, String> {
        let read = |path: &Path| {
            fs::read(path)
                .map_err(|err| err.to_string())
                .and_then(|bytes| {
                    serde_json::from_slice::<Value>(&bytes).map_err(|err| err.to_string())
                })
                .map_err(|err| format!("failed to read `{}`: {err}", path.display()))
        };
        let manifest_file = self.dir.join("lake-manifest.json");
        let manifest = read(&manifest_file)?;
        let entry = solcore_lean_entry(&manifest).ok_or_else(|| {
            format!(
                "`{}` has no package `{SOLCORE_LEAN_PACKAGE}`: the lakefile must require the Lean library",
                manifest_file.display()
            )
        })?;
        let resolved = self.package_dir(&manifest_file, entry)?;
        // Lake overlays these entries when it builds from the manifest.
        let file = self.dir.join(".lake/package-overrides.json");
        if file
            .try_exists()
            .map_err(|err| format!("{}: {err}", file.display()))?
            && let Some(entry) = solcore_lean_entry(&read(&file)?)
            && self.package_dir(&file, entry)? != resolved
        {
            return Err(format!(
                "`{}` overrides {SOLCORE_LEAN_PACKAGE} with a different directory. Remove or align that entry",
                file.display()
            ));
        }
        Ok(resolved)
    }

    fn package_dir(&self, manifest_file: &Path, entry: &Value) -> Result<PathBuf, String> {
        let field = |name: &str| {
            entry[name].as_str().ok_or_else(|| {
                format!(
                    "`{}`: package `{SOLCORE_LEAN_PACKAGE}` has no `{name}`",
                    manifest_file.display()
                )
            })
        };
        let kind = field("type")?;
        if kind != "path" {
            return Err(format!(
                "`{}`: expected a path for package `{SOLCORE_LEAN_PACKAGE}`, found `{kind}`",
                manifest_file.display()
            ));
        }
        // Lake loads the package's configuration from this file, relative to its directory.
        if entry.get("configFile").is_some() {
            let config = field("configFile")?;
            if !matches!(config, "lakefile" | "lakefile.lean") {
                return Err(format!(
                    "`{}`: package `{SOLCORE_LEAN_PACKAGE}` must use its own `lakefile.lean`, found `{config}`",
                    manifest_file.display()
                ));
            }
        }
        let dir = self.dir.join(field("dir")?);
        Ok(fs::canonicalize(&dir).unwrap_or(dir))
    }

    /// Run `lake build` on the lakefile's default targets and on every file of `ProofFiles`,
    /// each named by its path, so that Lake checks each file whether or not a default target or
    /// an import reaches it. Check the built modules on success. Only a failed build needs
    /// probes to find which files are out of date.
    fn lake_build(&self, generated: Generated, lean: &Path) -> Result<i32, String> {
        let files = ProofFiles::collect(&self.dir, generated).map_err(|err| {
            format!(
                "failed to list the proofs' files in `{}`: {err}",
                self.dir.display()
            )
        })?;
        let status = self
            .lake(lean)
            .args(["build", "@"])
            .args(files.all())
            .status()
            .map_err(|err| self.lake_error(err))?;
        let code = exit_code(status);
        if code == 0 {
            eprintln!("solcore prove: built {}", files.describe());
            return self.check_modules(lean, &files);
        }
        let unchecked = files.unchecked(|paths| self.probe(lean, paths))?;
        if unchecked.is_empty() {
            eprintln!("solcore prove: every proof file is up to date, but `lake build` failed");
        }
        let mut refused = false;
        for (what, reason) in &unchecked {
            match reason {
                Some(reason) => {
                    refused = true;
                    eprintln!("solcore prove: not checked: {what} (Lake: {reason})");
                }
                None => eprintln!("solcore prove: not checked: {what}"),
            }
        }
        if refused {
            eprintln!(
                "solcore prove: each `.lean` file of the proofs must be a module of one of the \
                 lakefile's libraries, as `Main.lean` and the files under `Main/` are of \
                 `lean_lib Main where globs := #[.andSubmodules `Main]`"
            );
        }
        Ok(code)
    }

    /// Run the checker from the same Lean library as the build.
    fn check_modules(&self, lean: &Path, files: &ProofFiles) -> Result<i32, String> {
        let modules = files.project().count();
        if modules == 0 {
            return Err("solcore prove: no project modules to check".to_owned());
        }
        let script = lean.join("scripts/check-project-proofs.lean");
        if !script.is_file() {
            return Err(format!(
                "solcore prove: missing checker `{}`",
                script.display()
            ));
        }
        let output = self
            .lake(lean)
            .args(["env", "lean", "-j1", "--run"])
            .arg(&script)
            .arg(CHECK_VERSION)
            .args(files.project())
            .stderr(Stdio::inherit())
            .output()
            .map_err(|err| self.lake_error(err))?;
        let code = exit_code(output.status);
        if code == 0
            && let Some(theorems) = checked_theorems(&output.stdout, modules)
        {
            eprintln!(
                "solcore prove: checked {} and replayed {}",
                count(theorems, "theorem"),
                count(modules, "project module")
            );
            return Ok(0);
        }
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            eprintln!("{line}");
        }
        if code != 0 {
            eprintln!(
                "solcore prove: project proof check failed (exit {code}, `{}`)",
                script.display()
            );
            return Ok(code);
        }
        Err(format!(
            "solcore prove: missing or incompatible result from `{}`. Expected solcore-proofs-{CHECK_VERSION} \
             for {}",
            script.display(),
            count(modules, "module")
        ))
    }

    /// Ask Lake, without building, whether `files` are built and up to date.
    fn probe(&self, lean: &Path, files: &[&Path]) -> Result<Probe, String> {
        let output = self
            .lake(lean)
            .args(["build", "--no-build", "--quiet"])
            .args(files)
            .output()
            .map_err(|err| self.lake_error(err))?;
        Ok(match output.status.code() {
            Some(0) => Probe::Checked,
            Some(LAKE_OUT_OF_DATE) => Probe::OutOfDate,
            _ => {
                let stderr = String::from_utf8_lossy(&output.stderr);
                let line = stderr
                    .lines()
                    .find_map(|line| line.strip_prefix("error: "))
                    .or_else(|| stderr.lines().find(|line| !line.trim().is_empty()))
                    .map_or_else(
                        || {
                            format!(
                                "`lake build --no-build` exited with {}",
                                exit_code(output.status)
                            )
                        },
                        str::to_owned,
                    );
                Probe::Refused(line)
            }
        })
    }

    fn lake_error(&self, err: io::Error) -> String {
        if err.kind() == io::ErrorKind::NotFound {
            let pin = fs::read_to_string(self.dir.join("lean-toolchain"))
                .map(|s| format!("`{}` from `lean-toolchain`", s.trim()))
                .unwrap_or_else(|_| "the Lean toolchain".to_owned());
            format!(
                "could not find `lake` on PATH\nInstall elan. It installs {pin}, including Lake."
            )
        } else {
            format!("failed to run `lake` in `{}`: {err}", self.dir.display())
        }
    }
}

/// The version passed to the checker and required in its reply.
const CHECK_VERSION: &str = "v1";

/// Require a single, versioned completion line covering every source we passed.
fn checked_theorems(stdout: &[u8], modules: usize) -> Option<usize> {
    let mut lines = std::str::from_utf8(stdout).ok()?.lines();
    let count = lines
        .next()?
        .strip_prefix(&format!("solcore-proofs-{CHECK_VERSION} {modules} "))?;
    if lines.next().is_some() || !count.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    count.parse().ok()
}

/// The Lean library's Lake package name.
const SOLCORE_LEAN_PACKAGE: &str = "solcore-lean";

/// Lake prints the name with guillemets in the manifest and uses the bare name on disk.
fn solcore_lean_entry(manifest: &Value) -> Option<&Value> {
    manifest["packages"]
        .as_array()?
        .iter()
        .rfind(|entry| entry["name"] == "«solcore-lean»" || entry["name"] == SOLCORE_LEAN_PACKAGE)
}

/// The exit status of `lake build --no-build` when a target is not up to date.
const LAKE_OUT_OF_DATE: i32 = 3;

/// What `lake build --no-build` says of some files.
enum Probe {
    /// Built, and up to date with their sources and imports.
    Checked,
    /// Not built since they or their imports last changed, or their build failed.
    OutOfDate,
    /// Lake does not take them as targets; its error.
    Refused(String),
}

/// The `.lean` files a run builds, by their paths relative to the proof directory.
struct ProofFiles {
    /// The proofs: every `.lean` file outside `.lake` and `.solcore`, the lakefile aside.
    own: Vec<PathBuf>,
    /// The generated loaders, in `.solcore/Sol` (`.solcore/SolStd` in std's own proofs).
    loaders: Vec<PathBuf>,
    /// The copy of std's proofs in `.solcore/StdProofs`, std's loader included.
    std: Vec<PathBuf>,
}

impl ProofFiles {
    fn collect(dir: &Path, generated: Generated) -> io::Result<Self> {
        let generated_dir = Path::new(".solcore");
        let mut files = Self {
            own: Vec::new(),
            loaders: Vec::new(),
            std: Vec::new(),
        };
        lean_files(
            dir,
            Path::new(""),
            &[".solcore", "lakefile.lean"],
            &mut files.own,
        )?;
        lean_files(
            dir,
            &generated_dir.join(generated.root()),
            &[],
            &mut files.loaders,
        )?;
        if matches!(generated, Generated::Project) {
            lean_files(
                dir,
                &generated_dir.join(STD_PROOFS),
                &["lakefile.lean"],
                &mut files.std,
            )?;
        }
        Ok(files)
    }

    /// Replay std's modules only when std is the root package. A project's copy supplies imports.
    fn project(&self) -> impl Iterator<Item = &PathBuf> {
        self.own.iter().chain(&self.loaders)
    }

    fn all(&self) -> impl Iterator<Item = &PathBuf> {
        self.project().chain(&self.std)
    }

    fn describe(&self) -> String {
        let mut parts = vec![
            count(self.own.len(), "proof file"),
            count(self.loaders.len(), "generated loader"),
        ];
        if !self.std.is_empty() {
            parts.push(format!("{} of std's proofs", count(self.std.len(), "file")));
        }
        let last = parts.pop().unwrap_or_default();
        if parts.is_empty() {
            last
        } else {
            format!("{} and {last}", parts.join(", "))
        }
    }

    /// What `probe` does not find checked, with Lake's error where it refused a file: each of
    /// the proofs and loaders by its path, std's proofs as a whole. A group Lake finds checked
    /// at once is not asked about file by file.
    fn unchecked(
        &self,
        probe: impl Fn(&[&Path]) -> Result<Probe, String>,
    ) -> Result<Vec<(String, Option<String>)>, String> {
        let mut unchecked = Vec::new();
        let mut record = |what: String, result: Probe| match result {
            Probe::Checked => {}
            Probe::OutOfDate => unchecked.push((what, None)),
            Probe::Refused(reason) => unchecked.push((what, Some(reason))),
        };
        for group in [&self.own, &self.loaders] {
            let paths: Vec<&Path> = group.iter().map(PathBuf::as_path).collect();
            if paths.is_empty() || matches!(probe(&paths)?, Probe::Checked) {
                continue;
            }
            for path in paths {
                record(path.display().to_string(), probe(&[path])?);
            }
        }
        if !self.std.is_empty() {
            let paths: Vec<&Path> = self.std.iter().map(PathBuf::as_path).collect();
            let copy = Path::new(".solcore").join(STD_PROOFS);
            record(
                format!("std's proofs in {}", copy.display()),
                probe(&paths)?,
            );
        }
        Ok(unchecked)
    }
}

fn count(n: usize, noun: &str) -> String {
    if n == 1 {
        format!("1 {noun}")
    } else {
        format!("{n} {noun}s")
    }
}

/// Push the `.lean` files under `dir/relative` to `files`, by their paths relative to `dir`, in
/// order. Lake's output `.lake` is left out at any depth, and the names in `skip` at the top.
fn lean_files(
    dir: &Path,
    relative: &Path,
    skip: &[&str],
    files: &mut Vec<PathBuf>,
) -> io::Result<()> {
    let mut entries = fs::read_dir(dir.join(relative))?.collect::<io::Result<Vec<_>>>()?;
    entries.sort_by_key(fs::DirEntry::file_name);
    for entry in entries {
        let name = entry.file_name();
        if name == ".lake" || skip.iter().any(|skipped| name == *skipped) {
            continue;
        }
        let path = relative.join(&name);
        if entry.file_type()?.is_dir() {
            lean_files(dir, &path, &[], files)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "lean")
        {
            files.push(path);
        }
    }
    Ok(())
}

/// Write `documents` and their loaders to `proof_dir`'s `.solcore/Sol` or `.solcore/SolStd`.
fn generate(
    proof_dir: &Path,
    documents: Vec<specialize::SailDocument>,
    generated: Generated,
) -> Result<usize, String> {
    let generated_dir = proof_dir.join(".solcore");
    sync_generated_files(&generated_dir, documents, generated).map_err(|err| {
        format!(
            "failed to update generated proofs in `{}`: {err}",
            generated_dir.display()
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

/// Make `copy` a copy of std's proofs `source`, writing only the files whose bytes changed.
fn copy_std_proofs(source: &Path, copy: &Path) -> io::Result<usize> {
    ensure_generated_dir(copy)?;
    copy_dir(source, copy, true)
}

/// Lake checks the cache against its traces and rebuilds mismatches, so the driver
/// needs no version check.
fn seed_std_build(source: &Path, copy: &Path) -> io::Result<bool> {
    const STAGING: &str = ".solcore-build";
    let lake = copy.join(".lake");
    let staging = lake.join(STAGING);
    let build = lake.join("build");
    if !staging.try_exists()? && (build.try_exists()? || !source.try_exists()?) {
        return Ok(false);
    }
    ensure_generated_dir(&lake)?;

    // Serialize cleanup and copying on a file in the project, never in std.
    let lock = fs::File::open(copy.join("lean-toolchain"))?;
    lock.lock()?;
    if staging.try_exists()? {
        fs::remove_dir_all(&staging)?;
    }
    if build.try_exists()? || !source.try_exists()? {
        return Ok(false);
    }

    let temp = tempfile::Builder::new()
        .prefix(STAGING)
        .rand_bytes(0)
        .tempdir_in(&lake)?;
    copy_dir(source, temp.path(), false)?;
    // Lake may have created an empty build during the copy. Use tempfile's
    // no-replace rename and keep the TempDir alive for cleanup on failure.
    tempfile::TempPath::try_from_path(temp.path())?.persist_noclobber(build)?;
    Ok(true)
}

fn copy_dir(source: &Path, target: &Path, top: bool) -> io::Result<usize> {
    // Each entry to copy, and whether it is a directory.
    let mut entries = BTreeMap::new();
    for entry in fs::read_dir(source)? {
        let entry = entry?;
        let name = entry.file_name();
        if top && is_output(&name) {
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
        (top && is_output(name))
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

fn is_output(name: &OsStr) -> bool {
    STD_PROOFS_OUTPUT.iter().any(|output| name == *output)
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

/// The module root of `library`'s loader: `SolStd` for std, `Sol` for a project's library.
fn module_root(library: &str) -> &'static str {
    if library == "std" { STD_ROOT } else { "Sol" }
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
        loader.push_str(&format!(
            "import {}.{}\n",
            module_root(dependency),
            module_segment(dependency)
        ));
    }
    loader.push_str(&format!(
        "\nsolcore_load_project Sol.{segment} from \"{json}\" hash \"{}\"\n",
        doc.hash
    ));
    Ok(loader)
}

/// Write `documents` and their loaders to `dir/Sol` (a project's) or `dir/SolStd` (std's), and
/// remove everything else in `dir` but a project's copy of std's proofs.
fn sync_generated_files(
    dir: &Path,
    documents: Vec<specialize::SailDocument>,
    generated: Generated,
) -> io::Result<usize> {
    let mut files = Vec::with_capacity(documents.len() * 2);
    for doc in documents {
        debug_assert_eq!(module_root(&doc.library), generated.root());
        let segment = module_segment(&doc.library);
        let json = format!("{}.sail.json", doc.library);
        let loader = lean_loader(&doc, &json, &segment)?;
        files.extend([(json, doc.text), (format!("{segment}.lean"), loader)]);
    }
    let expected: BTreeSet<_> = files.iter().map(|(file, _)| OsStr::new(file)).collect();
    let mut retained = BTreeSet::new();

    fs::create_dir_all(dir.parent().expect("generated directory has a parent"))?;
    ensure_generated_dir(dir)?;
    prune(dir, |name, kind| generated.keeps(name, kind))?;
    let sol = dir.join(generated.root());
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
    fn project_check_requires_an_unsigned_theorem_count_on_one_line() {
        assert_eq!(checked_theorems(b"solcore-proofs-v1 2 0\n", 2), Some(0));
        assert_eq!(checked_theorems(b"solcore-proofs-v1 2 12\r\n", 2), Some(12));
        for reply in [
            &b"solcore-proofs-v1 2 "[..],
            b"solcore-proofs-v1 2 +7",
            b"solcore-proofs-v1 2 -7",
            b"solcore-proofs-v1 2 18446744073709551616",
            b"solcore-proofs-v1 2 7 extra",
            b"solcore-proofs-v1 2 7\n\n",
            b"warning\nsolcore-proofs-v1 2 7",
            b"solcore-proofs-v1 2 7\xff",
        ] {
            assert_eq!(checked_theorems(reply, 2), None, "{reply:?}");
        }
    }

    #[test]
    fn a_copy_of_std_alone_gives_no_project_modules_to_check() {
        let dir = tempfile::tempdir().unwrap();
        let build = ProofBuild {
            dir: dir.path().to_owned(),
            no_build: false,
        };
        let files = ProofFiles {
            own: Vec::new(),
            loaders: Vec::new(),
            std: vec![PathBuf::from(".solcore/StdProofs/StdProofs.lean")],
        };
        assert_eq!(
            build.check_modules(dir.path(), &files).unwrap_err(),
            "solcore prove: no project modules to check"
        );
    }

    #[test]
    fn solcore_lean_in_the_tutorial_and_std_manifests() {
        let driver = Path::new(env!("CARGO_MANIFEST_DIR"));
        for (package, fixture) in [
            ("examples/tutorial", "tutorial-manifest.json"),
            ("std", "std-manifest.json"),
        ] {
            let path = driver
                .join("../..")
                .join(package)
                .join("proofs/lake-manifest.json");
            // Git ignores Lake's manifests. The fixtures use paths relative to each project.
            let file = if path.try_exists().unwrap() {
                path
            } else {
                driver.join("tests/fixtures/prove").join(fixture)
            };
            let manifest: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
            let entry =
                solcore_lean_entry(&manifest).unwrap_or_else(|| panic!("{}", file.display()));
            assert_eq!(entry["name"], "«solcore-lean»");
            assert_eq!(entry["type"], "path");
        }
    }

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

    fn document(library: &str, depends: &[&str], hash: &str) -> specialize::SailDocument {
        let depends: Vec<_> = depends
            .iter()
            .map(|library| serde_json::json!({ "library": library }))
            .collect();
        specialize::SailDocument {
            library: library.into(),
            text: serde_json::json!({
                "format": specialize::SailDocument::FORMAT,
                "depends": depends,
            })
            .to_string(),
            hash: hash.into(),
            written: 0,
            without_body: 0,
            refused: Vec::new(),
        }
    }

    #[test]
    fn std_loader_loads_std_and_checks_no_shipped_std() {
        assert_eq!(
            lean_loader(&document("std", &[], "ab12"), "std.sail.json", "Std").unwrap(),
            "import Solcore.Prove.Project.Load\n\nsolcore_load_project Sol.Std from \"std.sail.json\" hash \"ab12\"\n"
        );
    }

    #[test]
    fn loaders_import_std_from_its_own_root_and_a_library_from_sol() {
        assert_eq!(
            lean_loader(
                &document("main", &["std"], "cd34"),
                "main.sail.json",
                "Main"
            )
            .unwrap(),
            "import Solcore.Prove.Project.Load\nimport SolStd.Std\n\nsolcore_load_project Sol.Main from \"main.sail.json\" hash \"cd34\"\n"
        );
        assert_eq!(
            lean_loader(
                &document("main", &["extra"], "cd34"),
                "main.sail.json",
                "Main"
            )
            .unwrap(),
            "import Solcore.Prove.Project.Load\nimport Sol.Extra\n\nsolcore_load_project Sol.Main from \"main.sail.json\" hash \"cd34\"\n"
        );
    }

    #[test]
    fn std_generation_writes_sol_std_and_removes_an_old_sol() {
        let dir = tempfile::tempdir().unwrap();
        let generated = dir.path().join(".solcore");
        for file in [
            "Sol/Std.lean",
            "Sol/std.sail.json",
            "StdProofs/lakefile.lean",
        ] {
            let path = generated.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "old").unwrap();
        }
        let std = || vec![document("std", &[], "ab12")];

        assert_eq!(
            sync_generated_files(&generated, std(), Generated::Std).unwrap(),
            2
        );
        let names = |dir: &Path| {
            let mut names: Vec<_> = fs::read_dir(dir)
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort();
            names
        };
        assert_eq!(names(&generated), ["SolStd"]);
        assert_eq!(
            names(&generated.join("SolStd")),
            ["Std.lean", "std.sail.json"]
        );
        assert!(
            fs::read_to_string(generated.join("SolStd/Std.lean"))
                .unwrap()
                .contains("solcore_load_project Sol.Std from \"std.sail.json\" hash \"ab12\"")
        );
        assert_eq!(
            sync_generated_files(&generated, std(), Generated::Std).unwrap(),
            0
        );

        // A project's `.solcore` keeps its copy of std's proofs and drops a stale `SolStd`.
        fs::create_dir(generated.join(STD_PROOFS)).unwrap();
        let main = vec![document("main", &["std"], "cd34")];
        assert_eq!(
            sync_generated_files(&generated, main, Generated::Project).unwrap(),
            2
        );
        assert_eq!(names(&generated), ["Sol", "StdProofs"]);
        assert_eq!(
            names(&generated.join("Sol")),
            ["Main.lean", "main.sail.json"]
        );
    }

    #[test]
    fn toolchain_check_names_both_toolchains() {
        let dir = tempfile::tempdir().unwrap();
        let (copy, project) = (dir.path().join("copy"), dir.path().join("project"));
        fs::create_dir(&copy).unwrap();
        fs::create_dir(&project).unwrap();
        fs::write(copy.join("lean-toolchain"), "leanprover/lean4:v4.37.0\n").unwrap();
        let (copy_file, project_file) = (
            copy.join("lean-toolchain").display().to_string(),
            project.join("lean-toolchain").display().to_string(),
        );
        let error = check_toolchain(&copy, &project).unwrap_err();
        assert!(error.contains(&project_file), "{error}");

        fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.37.0").unwrap();
        check_toolchain(&copy, &project).unwrap();

        fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.0.0\n").unwrap();
        let error = check_toolchain(&copy, &project).unwrap_err();
        for part in [
            format!("{copy_file}` use Lean toolchain `leanprover/lean4:v4.37.0`"),
            format!("{project_file}` is `leanprover/lean4:v4.0.0`"),
        ] {
            assert!(error.contains(&part), "{error}");
        }
    }

    #[test]
    fn std_build_copy_keeps_an_empty_build_and_clears_interrupted_copies() {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("std/proofs/.lake/build");
        let copy = dir.path().join("StdProofs");
        let lake = copy.join(".lake");
        let staging = lake.join(".solcore-build");
        fs::create_dir_all(&staging).unwrap();
        fs::write(copy.join("lean-toolchain"), "toolchain").unwrap();
        fs::write(staging.join("partial"), "partial").unwrap();
        assert!(!seed_std_build(&source, &copy).unwrap());
        assert!(!staging.exists());
        assert!(!source.exists());

        fs::create_dir_all(&source).unwrap();
        fs::write(source.join("trace"), "std").unwrap();
        let build = lake.join("build");
        fs::create_dir(&build).unwrap();
        assert!(!seed_std_build(&source, &copy).unwrap());
        assert!(fs::read_dir(build).unwrap().next().is_none());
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
            (".solcore/SolStd/Std.lean", "source loader"),
            ("lake-manifest.json", "{}"),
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
        write(copy.join(".solcore/SolStd/Std.lean"), "copy loader");
        write(copy.join("lake-manifest.json"), "copy manifest");
        write(copy.join("Retired/Main.lean"), "stale");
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
            fs::read_to_string(copy.join(".solcore/SolStd/Std.lean")).unwrap(),
            "copy loader"
        );
    }
}
