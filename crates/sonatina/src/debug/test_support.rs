//! The fixtures `tests/ethdebug/types` and `tests/ethdebug/no-std`, lowered
//! to Hull, for the unit tests of this module.

use std::{
    collections::BTreeMap,
    path::PathBuf,
    sync::{Arc, Mutex, OnceLock},
};

use hir::{ast::item::Module, diag::DiagnosticLevel};
use nameres::{Db as _, module_id_from_key};
use parser::parse_file_to_hir;
use solcore_test_utils::{
    define_frontend_test_db, load_fixture_case_with_file_urls,
    load_reachable_modules_with_file_urls, repo_root_from_manifest,
};
use specialize::{SpecializeOptions, specialize_module};

define_frontend_test_db!(TestDb, hir_ty);

/// The options that the debug output needs: the slots of storage fields are
/// recorded.
fn debug_options() -> SpecializeOptions {
    SpecializeOptions {
        record_field_slots: true,
        ..SpecializeOptions::default()
    }
}

/// The database, entry module and Hull program of the fixture `types`. The
/// caller runs in a large stack (`run_in_large_stack`).
pub(super) fn lower() -> (
    &'static dyn hir_ty::Db,
    Module<'static>,
    hull::Program<'static>,
) {
    lower_case("types")
}

/// A fixture of `tests/ethdebug` that the tests of this module share. Lowering a
/// fixture takes seconds and the tests ask for the same few: each is lowered once,
/// by the first test that asks, and the others take a handle on its database,
/// which shares its tables, and a copy of the program.
struct Lowered {
    /// The handle that the fixture was lowered with, which hands out the others.
    db: Mutex<TestDb>,
    module: Module<'static>,
    program: hull::Program<'static>,
}

static LOWERED: Mutex<BTreeMap<String, Arc<OnceLock<Lowered>>>> = Mutex::new(BTreeMap::new());

/// The same for the fixture directory `tests/ethdebug/<case>`. The caller runs in
/// a large stack (`run_in_large_stack`).
pub(super) fn lower_case(
    case: &str,
) -> (
    &'static dyn hir_ty::Db,
    Module<'static>,
    hull::Program<'static>,
) {
    let cell = LOWERED
        .lock()
        .unwrap()
        .entry(case.to_owned())
        .or_default()
        .clone();
    let lowered = cell.get_or_init(|| {
        let (db, module, program) = lower_case_fresh(case);
        Lowered {
            db: Mutex::new(db.clone()),
            module,
            program,
        }
    });
    let handle: &'static TestDb = Box::leak(Box::new(lowered.db.lock().unwrap().clone()));
    (handle, lowered.module, lowered.program.clone())
}

fn lower_case_fresh(case: &str) -> (&'static TestDb, Module<'static>, hull::Program<'static>) {
    let db = Box::leak(Box::new(TestDb::default()));
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let case_dir: PathBuf = repo.join("tests/ethdebug").join(case);
    let entry = load_fixture_case_with_file_urls(db, &case_dir, &repo, BTreeMap::new());
    load_reachable_modules_with_file_urls(db, entry.clone());
    let db: &'static TestDb = &*db;
    let entry_id = module_id_from_key(db, &entry);
    let diagnostics = hir_ty::collect_frontend_diagnostics(db, entry_id);
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| diagnostic.level != DiagnosticLevel::Error),
        "frontend errors"
    );
    let file = db.module_file(entry_id).expect("entry source file");
    let module = parse_file_to_hir(db, file).module(db);
    let specialized = specialize_module(db, module, debug_options());
    assert!(specialized.diagnostics.is_empty(), "specialization");
    let emitted = hull::emit_module(db, &specialized.module, hull::EmitOptions::default());
    assert!(emitted.diagnostics.is_empty(), "Hull emission");
    (db, module, emitted.program)
}

/// Lowers the program of `dir` (a directory with a `main.sol`) and hands it to
/// `inspect`, without keeping the database. `None` when the program does not
/// lower: it has a diagnostic of the front end, of specialization or of Hull
/// emission, which is the case for a fixture that tests a diagnostic.
pub(super) fn with_lowered<R>(
    dir: &std::path::Path,
    inspect: impl for<'db> FnOnce(&'db dyn hir_ty::Db, &hull::Program<'db>) -> R,
) -> Option<R> {
    let mut db = TestDb::default();
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let entry = load_fixture_case_with_file_urls(&mut db, dir, &repo, BTreeMap::new());
    load_reachable_modules_with_file_urls(&mut db, entry.clone());
    let db = &db;
    let entry_id = module_id_from_key(db, &entry);
    let diagnostics = hir_ty::collect_frontend_diagnostics(db, entry_id);
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.level == DiagnosticLevel::Error)
    {
        return None;
    }
    let file = db.module_file(entry_id)?;
    let module = parse_file_to_hir(db, file).module(db);
    let specialized = specialize_module(db, module, debug_options());
    if !specialized.diagnostics.is_empty() {
        return None;
    }
    let emitted = hull::emit_module(db, &specialized.module, hull::EmitOptions::default());
    if !emitted.diagnostics.is_empty() {
        return None;
    }
    Some(inspect(db, &emitted.program))
}
