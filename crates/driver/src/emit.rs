use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use hir::{
    diag::{Diagnostic, DiagnosticCode},
    input::SourceFile,
    span::Span,
};
use nameres::{
    Db as _, LibraryId, ModuleId, ModuleTree, module_id_for_source_file, module_id_from_key,
    module_key_for_path,
};

use crate::{
    args::{Args, EmitTarget},
    db::DriverDb,
    diagnostics::render_diagnostics,
    paths::{module_fs_snapshot_for_roots, source_file_for_path},
};

#[derive(Debug)]
pub(crate) enum BackendFailure {
    Diagnostics(Vec<Diagnostic>),
    Message(String),
}

/// The outputs of a run, kept until every one of them is ready: a run that
/// fails writes none, and leaves those of an earlier run as they are.
#[derive(Default)]
pub(crate) struct Outputs {
    writes: Vec<(EmitTarget, String)>,
    /// The SAIL documents of this run, which the object sidecar names.
    documents: Vec<specialize::SailDocument>,
}

impl Outputs {
    fn file(&mut self, path: PathBuf, content: String) {
        self.writes.push((EmitTarget::File(path), content));
    }

    /// Writes every output in the order it was made, then reports the SAIL
    /// documents written.
    pub(crate) fn write(self, output_dir: Option<&Path>) -> Result<(), String> {
        for (target, content) in &self.writes {
            write_emit_output(target, output_dir, content)?;
        }
        for document in &self.documents {
            eprintln!(
                "SAIL document: {}: {} functions with a body, {} without ({})",
                document.library, document.written, document.without_body, document.hash
            );
            let mut forms = std::collections::BTreeMap::<&str, usize>::new();
            for (_, form) in &document.refused {
                *forms.entry(form.as_str()).or_default() += 1;
            }
            let mut forms = forms.into_iter().collect::<Vec<_>>();
            forms.sort_by_key(|&(_, count)| std::cmp::Reverse(count));
            for (form, count) in forms {
                eprintln!("SAIL document:   {count:5}  {form}");
            }
        }
        Ok(())
    }
}

pub(crate) fn abi_outputs(
    db: &DriverDb,
    entry: ModuleId<'_>,
    args: &Args,
    outputs: &mut Outputs,
) -> Result<(), String> {
    if !args.emit_abi {
        return Ok(());
    }

    let abis = compiler::collect_contract_abis(db, entry, compiler::AbiLibraryScope::Main)
        .map_err(|errors| {
            errors
                .into_iter()
                .map(format_abi_collection_error)
                .collect::<Vec<_>>()
                .join("\n")
        })?;
    for (name, abi) in abis {
        outputs.file(PathBuf::from(format!("{name}.abi")), abi);
    }
    Ok(())
}

/// The complete std document and those of the reachable application libraries.
pub(crate) fn sail_outputs(
    db: &DriverDb,
    entry_file: SourceFile,
    args: &Args,
    outputs: &mut Outputs,
) -> Result<(), String> {
    if !args.emit_sail {
        return Ok(());
    }
    let documents = sail_documents(db, entry_file, args)?;
    for document in &documents {
        outputs.file(
            PathBuf::from(format!("{}.sail.json", document.library)),
            document.text.clone(),
        );
    }
    outputs.documents = documents;
    Ok(())
}

pub(crate) fn sail_documents(
    db: &DriverDb,
    entry_file: SourceFile,
    args: &Args,
) -> Result<Vec<specialize::SailDocument>, String> {
    if let Some(entry) = module_id_for_source_file(db, entry_file)
        && let Some(cycle) = library_import_cycle(db, entry)
    {
        return Err(render_diagnostics(db, &[cycle], args).trim_end().to_owned());
    }
    let module = parser::parse_file_to_hir(db, entry_file).module(db);
    let std_db = checked_sail_std(db.module_tree().std_root(db), args)?;
    Ok(specialize::sail_documents(db, module, &std_db, &sha256))
}

/// A SAIL document records the hash of each library it depends on, so the
/// documents of a run need an order in which each library follows the ones it
/// imports. Libraries that import each other in a cycle have none: the run is
/// refused, naming the libraries on the cycle. The modules of one library may
/// import each other, since one document holds them all.
fn library_import_cycle<'db>(db: &'db DriverDb, entry: ModuleId<'db>) -> Option<Diagnostic> {
    let graph = nameres::module_graph(db, entry);
    // For each library, the libraries its modules import or re-export from,
    // each with the first module path that does.
    let mut edges = BTreeMap::<LibraryId, BTreeMap<LibraryId, Span<'db>>>::new();
    for &module in &graph.modules {
        let Some(file) = db.module_file(module) else {
            continue;
        };
        let from = module.library(db);
        let refs = nameres::module_imports(db, file);
        for path in refs.import_refs.into_iter().chain(refs.export_refs) {
            let span = path.span;
            let Ok(target) = nameres::resolve_module_path(db, module, path) else {
                continue;
            };
            let to = target.library(db);
            if to != from {
                edges
                    .entry(from.clone())
                    .or_default()
                    .entry(to.clone())
                    .or_insert(span);
            }
        }
    }
    let cycle = first_cycle(&edges)?;
    let names = cycle
        .iter()
        .map(|library| format!("`{}`", library_display(library)))
        .collect::<Vec<_>>();
    let (last, rest) = names.split_last()?;
    let mut diagnostic = Diagnostic::error(format!(
        "libraries {} and {last} import each other in a cycle, so they have no SAIL documents",
        rest.join(", ")
    ))
    .with_code(DiagnosticCode::MODULE_LIBRARY_IMPORT_CYCLE);
    for (index, from) in cycle.iter().enumerate() {
        let to = &cycle[(index + 1) % cycle.len()];
        let message = format!(
            "`{}` imports `{}` here",
            library_display(from),
            library_display(to)
        );
        let span = edges[from][to];
        diagnostic = if index == 0 {
            diagnostic.with_primary_label(db, span, Some(message))
        } else {
            diagnostic.with_secondary_label(db, span, Some(message))
        };
    }
    Some(
        diagnostic
            .with_note(
                "a SAIL document records the hash of each library it depends on, so it follows \
                 the documents of the libraries it imports",
            )
            .with_help("move what the libraries share into one library that the others import"),
    )
}

/// The first cycle met by a depth-first search over the libraries in order,
/// starting at its least library.
fn first_cycle<V>(edges: &BTreeMap<LibraryId, BTreeMap<LibraryId, V>>) -> Option<Vec<LibraryId>> {
    fn visit<V>(
        library: &LibraryId,
        edges: &BTreeMap<LibraryId, BTreeMap<LibraryId, V>>,
        path: &mut Vec<LibraryId>,
        done: &mut BTreeSet<LibraryId>,
    ) -> Option<Vec<LibraryId>> {
        if let Some(start) = path.iter().position(|on_path| on_path == library) {
            return Some(path[start..].to_vec());
        }
        if done.contains(library) {
            return None;
        }
        path.push(library.clone());
        for target in edges.get(library).into_iter().flat_map(BTreeMap::keys) {
            if let Some(cycle) = visit(target, edges, path, done) {
                return Some(cycle);
            }
        }
        path.pop();
        done.insert(library.clone());
        None
    }
    let mut done = BTreeSet::new();
    edges.keys().find_map(|library| {
        let mut cycle = visit(library, edges, &mut Vec::new(), &mut done)?;
        let least = (0..cycle.len()).min_by_key(|&index| &cycle[index])?;
        cycle.rotate_left(least);
        Some(cycle)
    })
}

fn library_display(library: &LibraryId) -> &str {
    match library {
        LibraryId::Main => "main",
        LibraryId::Std => "std",
        LibraryId::External(name) => name,
    }
}

/// Writes std's document alone, for a package that is std itself.
pub(crate) fn sail_std_document(
    std_root: &Path,
    args: &Args,
) -> Result<specialize::SailDocument, String> {
    let std_db = checked_sail_std(std_root, args)?;
    Ok(specialize::sail_std_document(&std_db, &sha256))
}

fn sha256(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};

    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn checked_sail_std(std_root: &Path, args: &Args) -> Result<DriverDb, String> {
    let std_db = load_sail_std(std_root)?;
    check_sail_std(&std_db).map_err(|(module, diagnostics)| {
        format!(
            "cannot emit SAIL document for {module}:\n{}",
            render_diagnostics(&std_db, &diagnostics, args),
        )
    })?;
    Ok(std_db)
}

fn check_sail_std(db: &DriverDb) -> Result<(), (String, Vec<Diagnostic>)> {
    for key in db.module_file_snapshot().files(db).keys() {
        let id = module_id_from_key(db, key);
        let diagnostics: Vec<_> = nameres::module_diagnostics_with_bodies(db, id)
            .into_iter()
            .chain(hir_ty::infer::check_module_types(db, id))
            .map(|diagnostic| diagnostic.lower(db))
            .collect();
        if !diagnostics.is_empty() {
            return Err((id.display(db).to_string(), diagnostics));
        }
    }
    Ok(())
}

/// A separate database keeps application definitions out of std inference,
/// and keeps the extra std modules out of the application's frontend and backends.
fn load_sail_std(root: &Path) -> Result<DriverDb, String> {
    let mut db = DriverDb::new();
    db.module_tree = Some(ModuleTree::new(
        &db,
        PathBuf::new(),
        root.to_owned(),
        Default::default(),
    ));
    let mut error = None;
    let snapshot = module_fs_snapshot_for_roots(&db, [root], |path, err| {
        error.get_or_insert_with(|| format!("cannot enumerate std at `{}`: {err}", path.display()));
    });
    if let Some(error) = error {
        return Err(error);
    }
    db.module_fs_snapshot = Some(snapshot);
    let mut files = rustc_hash::FxHashMap::default();
    for path in snapshot.existing_files(&db) {
        let key = module_key_for_path(LibraryId::Std, root, path)
            .ok_or_else(|| format!("invalid std module path `{}`", path.display()))?;
        let source = fs::read_to_string(path)
            .map_err(|err| format!("cannot read std module `{}`: {err}", path.display()))?;
        let file = source_file_for_path(&db, path, source)?;
        files.insert(key, file);
    }
    db.module_files = files;
    db.sync_module_file_snapshot();
    Ok(db)
}

fn format_abi_collection_error(error: compiler::AbiCollectionError) -> String {
    match error {
        compiler::AbiCollectionError::MissingModuleSource { module } => format!(
            "source for reachable module `{}` is unavailable while collecting contract ABIs",
            module.logical_path.join(".")
        ),
        compiler::AbiCollectionError::Render {
            contract, message, ..
        } => format!("failed to render ABI for contract `{contract}`: {message}"),
        compiler::AbiCollectionError::NameCollision {
            name,
            first_module,
            second_module,
        } => {
            let filename = format!("{name}.abi");
            let first_module = first_module.logical_path.join(".");
            let second_module = second_module.logical_path.join(".");
            format!(
                "cannot emit `{filename}` for contracts named `{name}` in both `{first_module}` and `{second_module}`; rename one contract to give each ABI a unique output filename"
            )
        }
    }
}

/// Whether a backend runs, and with it the compile-time evaluator.
pub(crate) fn backend_requested(args: &Args) -> bool {
    args.emit_hull.is_some()
        || args.emit_yul.is_some()
        || args.emit_sonatina.is_some()
        || args.emit_evm.is_some()
        || args.emit_sail_objects
}

/// The backends' outputs, after the SAIL documents of this run, which the
/// object sidecar names; `entry_path` is the entry module's logical path.
pub(crate) fn backend_outputs(
    db: &DriverDb,
    entry_file: SourceFile,
    entry_path: &[String],
    args: &Args,
    outputs: &mut Outputs,
) -> Result<Vec<Diagnostic>, BackendFailure> {
    if !backend_requested(args) {
        return Ok(Vec::new());
    }

    let stdout_backends = [
        ("--emit-hull", &args.emit_hull),
        ("--emit-yul", &args.emit_yul),
        ("--emit-sonatina", &args.emit_sonatina),
        ("--emit-evm", &args.emit_evm),
    ]
    .into_iter()
    .filter(|(_, target)| matches!(target.as_ref(), Some(EmitTarget::Stdout)))
    .map(|(option, _)| option)
    .collect::<Vec<_>>();
    if stdout_backends.len() > 1 {
        return Err(BackendFailure::Message(format!(
            "cannot write multiple backend outputs to stdout: {}",
            stdout_backends.join(", ")
        )));
    }

    let compiler::CheckedHull {
        program,
        diagnostics,
    } = compiler::build_checked_hull(db, entry_file, args.specialize_options)
        .map_err(BackendFailure::Diagnostics)?;

    if let Some(target) = &args.emit_hull {
        outputs
            .writes
            .push((target.clone(), hull::pretty_program(db, &program)));
    }
    if let Some(target) = &args.emit_yul {
        let yul = yul::render_hull_program_object(db, &program, args.emit_yul_object.as_deref())
            .map_err(|err| BackendFailure::Message(format!("Yul translation failed:\n  {err}")))?;
        outputs.writes.push((target.clone(), yul));
    }
    if let Some(target) = &args.emit_sonatina {
        let sonatina = sonatina::render_hull_program(db, &program).map_err(|err| {
            BackendFailure::Message(format!("Sonatina translation failed:\n  {err}"))
        })?;
        outputs.writes.push((target.clone(), sonatina));
    }
    if let Some(target) = &args.emit_evm {
        let code = emit_evm_code(db, &program, args)?;
        outputs.writes.push((target.clone(), code));
    }
    if args.emit_sail_objects {
        let sidecar =
            crate::sail_objects::sidecar(db, &program, entry_path, &outputs.documents, args)
                .map_err(|err| {
                    BackendFailure::Message(format!(
                        "cannot write {}: {err}",
                        crate::sail_objects::FILE_NAME
                    ))
                })?;
        outputs.file(PathBuf::from(crate::sail_objects::FILE_NAME), sidecar);
    }
    Ok(diagnostics)
}

/// Generates EVM bytecode with Sonatina and renders one object as `0x`-prefixed hex.
///
/// A program with contracts emits the creation code of the selected contract.
/// A program without contracts has no constructor, so its runtime code is
/// emitted instead.
fn emit_evm_code<'db>(
    db: &'db DriverDb,
    program: &hull::Program<'db>,
    args: &Args,
) -> Result<String, BackendFailure> {
    let objects = sonatina::compile_hull_program_to_evm(
        db,
        program,
        &sonatina::EvmCodegenOptions {
            opt_level: args.opt_level,
            optimize_runs: args.optimize_runs,
        },
    )
    .map_err(|err| BackendFailure::Message(format!("{err}")))?;
    let object = if program.objects.is_empty() {
        objects.first()
    } else {
        let names = program
            .objects
            .iter()
            .map(|object| object.name.as_str())
            .collect::<Vec<_>>();
        let name = match (args.emit_evm_object.as_deref(), names.as_slice()) {
            (Some(name), _) => name,
            (None, [name]) => name,
            (None, _) => {
                return Err(BackendFailure::Message(format!(
                    "EVM output requires one top-level object; found {} ({}); select one with --emit-evm-object",
                    names.len(),
                    names.join(", ")
                )));
            }
        };
        let object = objects.iter().find(|object| object.name == name);
        if object.is_none() {
            return Err(BackendFailure::Message(format!(
                "EVM object `{name}` not found; available top-level objects: {}",
                names.join(", ")
            )));
        }
        object
    }
    .ok_or_else(|| BackendFailure::Message("Sonatina produced no EVM objects".to_owned()))?;
    let bytes = if program.objects.is_empty() {
        &object.runtime
    } else {
        &object.init
    };
    Ok(format!("0x{}\n", hex_string(bytes)))
}

fn hex_string(bytes: &[u8]) -> String {
    use std::fmt::Write as _;

    bytes.iter().fold(String::new(), |mut hex, byte| {
        let _ = write!(hex, "{byte:02x}");
        hex
    })
}

fn write_emit_output(
    target: &EmitTarget,
    output_dir: Option<&Path>,
    content: &str,
) -> Result<(), String> {
    match target {
        EmitTarget::Stdout => {
            print!("{content}");
            Ok(())
        }
        EmitTarget::File(path) => write_output_file(path, output_dir, content),
    }
}

fn write_output_file(path: &Path, output_dir: Option<&Path>, content: &str) -> Result<(), String> {
    let path = emit_file_path(path, output_dir);
    if let Some(parent) = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed to create `{}`: {err}", parent.display()))?;
    }
    fs::write(&path, content).map_err(|err| format!("failed to write `{}`: {err}", path.display()))
}

fn emit_file_path(path: &Path, output_dir: Option<&Path>) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Some(output_dir) = output_dir {
        output_dir.join(path)
    } else {
        path.to_path_buf()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_std_modules_check_without_diagnostics() {
        std::thread::Builder::new()
            .stack_size(crate::COMPILER_STACK_SIZE)
            .spawn(|| {
                // The root is resolved as `resolve_std_root` resolves it. On Windows
                // `canonicalize` gives a verbatim `\\?\C:\` path, which std's file URLs
                // do not keep, so no module would be found by its file.
                let root = crate::paths::absolutize(
                    &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std"),
                )
                .unwrap();
                let db = load_sail_std(&root).unwrap();
                assert_eq!(
                    db.module_file_snapshot().files(&db).len(),
                    vfs::STD_FILES.len()
                );
                check_sail_std(&db).unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
