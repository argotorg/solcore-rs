//! Origins on compiled bytecode: the byte map keeps every code byte, debug info
//! does not change the bytes, and every mapped range names an origin of the
//! program.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::{Arc, Mutex, OnceLock},
};

use hir::{
    ast::function::{
        ExprKind as HirExprKind, FuncBody, StmtKind as HirStmtKind, YulStmt, YulStmtKind,
    },
    diag::{DiagnosticLevel, Offset},
    input::SourceFile,
    nameres::ident_text,
    span::{AnchorId, Span},
};
use hull::{
    Expr, ExprKind, Function, Program, Stmt, StmtKind, Ty,
    origin::{GeneratedReason, ResolvedOrigin, SourceTable},
};
use nameres::{Db as _, module_id_from_key};
use parser::parse_file_to_hir;
use solcore_sonatina::{
    CompileOptions, CompiledObject, OptLevel, compile_hull_program, translate_hull_program,
    translate_hull_program_with_origins,
};
use solcore_test_utils::{
    define_frontend_test_db, load_fixture_case_with_file_urls,
    load_reachable_modules_with_file_urls, repo_root_from_manifest, run_in_large_stack,
};
use sonatina_ir::{Module, ir_writer::ModuleWriter};
use specialize::{SpecializeOptions, specialize_module};

define_frontend_test_db!(TestDb, hir_ty);

const FIXTURES: [&str; 5] = [
    "forloops",
    "control-flow-capture-identity",
    "mini-erc20",
    "struct-fields",
    "deposit",
];
/// The fixture of the debug information of contract storage fields. It is not
/// under `tests/e2e`, which the attribution tests measure as a corpus.
const STORAGE_FIELDS: &str = "tests/ethdebug/storage-fields";
const STACK_VALUES: &str = "tests/ethdebug/stack-values";
/// The fewest locals that each fixture of `tests/ethdebug` must list over all its
/// statements (see `origin_listed_locals_follow_name_resolution`). Each minimum is
/// about half of what the fixture lists today. A fixture without a line here
/// fails the test, so that a new fixture gets a minimum.
const MINIMUM_LISTINGS: [(&str, usize); 10] = [
    ("calls", 900),
    ("case-types", 1900),
    ("storage-layout", 600),
    ("storage-custom", 400),
    ("storage-fields", 500),
    ("scopes", 800),
    ("stack-values", 500),
    ("storage-slots", 200),
    ("no-std", 6),
    ("types", 150),
];
/// The fixtures outside `tests/ethdebug` that the same check covers, with the
/// fewest locals each must list. `match_positions` has arms whose patterns hold
/// variables, and tests to the right of them.
const EXTRA_LISTINGS: [(&str, usize); 1] = [(MATCH_POSITIONS, 1800)];
const MATCH_POSITIONS: &str = "crates/hull/tests/fixtures/regressions/locations/match_positions";
/// The fewest locals each `tests/e2e` fixture of the corpus must list.
const MIN_E2E: usize = 500;
/// The conditional jumps of the functions of `match_positions` that have a
/// `match`, which are its tests: two for each switch on a type of two
/// constructors, one for each literal.
const BRANCHES: usize = 66;
const LEVELS: [OptLevel; 2] = [OptLevel::O0, OptLevel::O2];
/// The fixture of the `if` tests that has the `if`s of every shape.
const BRANCHES_FIXTURE: &str = "crates/sonatina/tests/fixtures/origin/branches";

/// The directories of `tests/ethdebug`, relative to the repository, each a program
/// of its own.
fn ethdebug_fixtures() -> Vec<String> {
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let mut found: Vec<String> = std::fs::read_dir(repo.join("tests/ethdebug"))
        .map(|entries| {
            entries
                .map(|entry| entry.unwrap().path())
                .filter(|path| path.join("main.sol").is_file())
                .map(|path| {
                    format!(
                        "tests/ethdebug/{}",
                        path.file_name().unwrap().to_string_lossy()
                    )
                })
                .collect()
        })
        .unwrap_or_default();
    found.sort();
    found
}

fn lower_fixture(name: &str) -> (&'static TestDb, Program<'static>) {
    lower_case(&format!("tests/e2e/{name}"))
}

/// A lowered program that every test of this binary shares. Lowering a fixture
/// takes seconds, and most tests lower the same fixtures: each program is lowered
/// once, by the first test that asks, and the others take a handle on its
/// database and a copy of the program. A handle shares the database's tables, so
/// a query that one test ran is not run again.
struct Lowered {
    /// The handle that the program was lowered with, which hands out the others.
    db: Mutex<TestDb>,
    program: Program<'static>,
}

type Shared<T> = Arc<OnceLock<T>>;

static LOWERED: Mutex<BTreeMap<String, Shared<Lowered>>> = Mutex::new(BTreeMap::new());

/// The compiled objects of a program of `LOWERED`, by its name, the optimization
/// level and whether debug information is asked for.
static COMPILED: Mutex<BTreeMap<CompiledKey, Shared<Arc<Vec<CompiledObject>>>>> =
    Mutex::new(BTreeMap::new());

/// The fixture, the optimization level and whether debug information is on.
type CompiledKey = (String, u8, bool);

/// The program of the fixture in `name`, a directory relative to the repository.
/// The programs of two calls are equal; a test that changes one changes its own
/// copy.
fn lower_case(name: &str) -> (&'static TestDb, Program<'static>) {
    let cell = LOWERED
        .lock()
        .unwrap()
        .entry(name.to_owned())
        .or_default()
        .clone();
    let lowered = cell.get_or_init(|| {
        let (db, program) = lower_case_fresh(name);
        Lowered {
            db: Mutex::new(db.clone()),
            program,
        }
    });
    let handle: &'static TestDb = Box::leak(Box::new(lowered.db.lock().unwrap().clone()));
    (handle, lowered.program.clone())
}

/// Lowers the fixture in `name` again, which gives a database of its own.
fn lower_case_fresh(name: &str) -> (&'static TestDb, Program<'static>) {
    let db = Box::leak(Box::new(TestDb::default()));
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let case_dir: PathBuf = repo.join(name);
    let entry = load_fixture_case_with_file_urls(db, &case_dir, &repo, BTreeMap::new());
    load_reachable_modules_with_file_urls(db, entry.clone());
    let db: &'static TestDb = &*db;
    let entry_id = module_id_from_key(db, &entry);
    let diagnostics = hir_ty::collect_frontend_diagnostics(db, entry_id);
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| diagnostic.level != DiagnosticLevel::Error),
        "{name}: frontend errors"
    );
    let file = db.module_file(entry_id).expect("entry source file");
    let hir = parse_file_to_hir(db, file).module(db);
    let specialized = specialize_module(db, hir, SpecializeOptions::default());
    assert!(specialized.diagnostics.is_empty(), "{name}: specialization");
    let emitted = hull::emit_module(db, &specialized.module, hull::EmitOptions::default());
    assert!(emitted.diagnostics.is_empty(), "{name}: Hull emission");
    (db, emitted.program)
}

fn compile(
    db: &'static TestDb,
    program: &Program<'static>,
    opt_level: OptLevel,
    debug_info: bool,
) -> Vec<CompiledObject> {
    let options = CompileOptions {
        opt_level,
        debug_info,
    };
    compile_hull_program(db, program, options).expect("compilation succeeds")
}

/// The objects that the program of the fixture in `name` (see `lower_case`)
/// compiles to. Each combination is compiled once for all tests.
fn compiled(name: &str, opt_level: OptLevel, debug_info: bool) -> Arc<Vec<CompiledObject>> {
    let key = (name.to_owned(), opt_level as u8, debug_info);
    let cell = COMPILED.lock().unwrap().entry(key).or_default().clone();
    cell.get_or_init(|| {
        let (db, program) = lower_case(name);
        Arc::new(compile(db, &program, opt_level, debug_info))
    })
    .clone()
}

/// Without debug info nothing is stamped, with it every statement
/// stamps its instructions: the bytes must be the same.
#[test]
fn origin_debug_info_does_not_change_the_bytes() {
    run_in_large_stack(|| {
        let names = FIXTURES
            .map(|name| format!("tests/e2e/{name}"))
            .into_iter()
            .chain([STORAGE_FIELDS, STACK_VALUES, MATCH_POSITIONS].map(str::to_owned));
        for name in names {
            for opt_level in LEVELS {
                let plain = compiled(&name, opt_level, false);
                let mapped = compiled(&name, opt_level, true);
                assert_eq!(plain.len(), mapped.len(), "{name} {opt_level:?}");
                for (plain, mapped) in plain.iter().zip(mapped.iter()) {
                    assert_eq!(plain.contract, mapped.contract);
                    assert_eq!(plain.init.bytes, mapped.init.bytes, "{name} {opt_level:?}");
                    assert_eq!(
                        plain.runtime.as_ref().map(|section| &section.bytes),
                        mapped.runtime.as_ref().map(|section| &section.bytes),
                        "{name} {opt_level:?}"
                    );
                    assert!(plain.init.map.is_empty());
                    assert_eq!(plain.init.code_len, None);
                    assert!(!mapped.init.map.is_empty());
                    let sections = [Some(&mapped.init), mapped.runtime.as_ref()];
                    for section in sections.into_iter().flatten() {
                        let len = section.code_len.expect("debug info gives the code length");
                        assert!(len as usize <= section.bytes.len(), "{name} {opt_level:?}");
                    }
                }
            }
        }
    });
}

/// The number of values of `module` that carry a value label.
fn labelled_values(module: &Module) -> usize {
    let mut labelled = 0;
    for func in module.funcs() {
        module.func_store.view(func, |function| {
            let mut values = function.arg_values.to_vec();
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    values.extend(function.dfg.inst_results(inst));
                }
            }
            labelled += values
                .into_iter()
                .filter(|&value| !function.dfg.value_labels(value).is_empty())
                .count();
        });
    }
    labelled
}

/// Value labels are only observed from the values lowering already makes: the
/// IR of a lowering that labels is the IR of one that does not, text and value
/// numbers included. The labelling lowering is the one that stamps origins.
#[test]
fn value_labels_do_not_change_the_ir() {
    run_in_large_stack(|| {
        let cases = FIXTURES
            .into_iter()
            .map(|name| (name, lower_fixture(name)))
            .chain(
                [STORAGE_FIELDS, STACK_VALUES, MATCH_POSITIONS]
                    .map(|name| (name, lower_case(name))),
            );
        let mut labelled = 0;
        for (name, (db, program)) in cases {
            let plain = translate_hull_program(db, &program).expect("lowering succeeds");
            let stamped =
                translate_hull_program_with_origins(db, &program).expect("lowering succeeds");
            assert_eq!(
                ModuleWriter::new(&plain).dump_string(),
                ModuleWriter::new(&stamped).dump_string(),
                "{name}"
            );
            assert_eq!(labelled_values(&plain), 0, "{name}");
            labelled += labelled_values(&stamped);
        }
        assert!(labelled > 0, "no value of any fixture has a label");
    });
}

#[test]
fn origin_strings_parse_and_name_files_of_the_program() {
    run_in_large_stack(|| {
        for name in FIXTURES {
            let (db, program) = lower_fixture(name);
            let table = SourceTable::from_program(db, &program);
            for opt_level in LEVELS {
                let mut storage_helper_bytes = 0;
                for object in compiled(&format!("tests/e2e/{name}"), opt_level, true).iter() {
                    assert!(!object.contract.is_empty());
                    for range in object.runtime.iter().flat_map(|section| &section.map) {
                        let Ok(text) = &range.origin else { continue };
                        let origin = ResolvedOrigin::parse(text)
                            .unwrap_or_else(|err| panic!("{name} {opt_level:?}: {err}"));
                        assert!(table.id(&origin.url).is_some(), "{name}: {}", origin.url);
                        if origin.generated == Some(GeneratedReason::StorageHelper) {
                            storage_helper_bytes += range.end - range.start;
                        }
                    }
                }
                // The storage helper of mini-erc20 is generated code, not a
                // range of the contract's text.
                if name == "mini-erc20" {
                    assert!(storage_helper_bytes > 0, "{opt_level:?}");
                }
            }
        }
    });
}

#[test]
fn origin_is_stamped_on_inline_yul_function_bodies() {
    run_in_large_stack(|| {
        let (db, program) = lower_fixture("asm-break-continue-leave");
        let module = translate_hull_program_with_origins(db, &program).expect("lowering succeeds");
        let mut yul_functions = 0;
        for func in module.funcs() {
            let is_yul = module
                .ctx
                .get_sig(func)
                .is_some_and(|sig| sig.name().starts_with("solcore_yul_fn_"));
            if !is_yul {
                continue;
            }
            yul_functions += 1;
            let (total, stamped) = module.func_store.view(func, |function| {
                let mut counts = (0, 0);
                for block in function.layout.iter_block() {
                    for inst in function.layout.iter_inst(block) {
                        counts.0 += 1;
                        counts.1 += usize::from(function.inst_frontend_origin(inst).is_some());
                    }
                }
                counts
            });
            // Only the implicit return that ends the function has no statement.
            assert!(stamped >= 1 && stamped + 1 >= total, "{stamped} of {total}");
        }
        assert!(yul_functions > 0);
    });
}

const URL: &str = "memory:///origin.sol";

fn mstore<'db>(span: Span<'db>) -> Stmt<'db> {
    let word = |value| Expr::word(span, value);
    let call = ExprKind::Call {
        callee: "mstore".into(),
        args: vec![word("0"), word("1")],
    };
    Stmt {
        span,
        kind: StmtKind::Expr(Expr {
            span,
            ty: Ty::unit(span),
            kind: call,
        }),
    }
}

/// `probe` is one block, at bytes 0 to 40, around two memory writes. The first
/// has a zero-width span, the second the bytes 10 to 20.
fn probe_program(db: &TestDb) -> Program<'_> {
    let file = SourceFile::new(db, URL.parse().unwrap(), Some("x".repeat(64)));
    let span = |begin, end| {
        Span::new(
            AnchorId::root(db, file),
            Offset::new(begin),
            Offset::new(end),
        )
    };
    let whole = span(0, 40);
    let block = StmtKind::Block(vec![mstore(span(5, 5)), mstore(span(10, 20))]);
    Program {
        debug: Default::default(),
        span: whole,
        entry_points: Vec::new(),
        functions: vec![Function {
            span: whole,
            generated: None,
            name: "probe".into(),
            args: Vec::new(),
            ret: Ty::unit(whole),
            body: vec![Stmt {
                span: whole,
                kind: block,
            }],
        }],
        objects: Vec::new(),
    }
}

/// The origin of each instruction of `probe`, in layout order.
fn probe_origins(module: &Module) -> Vec<Option<String>> {
    let probe = module
        .funcs()
        .into_iter()
        .find(|&func| {
            module
                .ctx
                .get_sig(func)
                .is_some_and(|sig| sig.name().ends_with("_probe"))
        })
        .expect("the program has `probe`");
    module.func_store.view(probe, |function| {
        let mut origins = Vec::new();
        for block in function.layout.iter_block() {
            for inst in function.layout.iter_inst(block) {
                origins.push(function.inst_frontend_origin(inst).map(str::to_owned));
            }
        }
        origins
    })
}

#[test]
fn origin_of_a_statement_with_a_zero_width_span_stays_unmapped() {
    let db = TestDb::default();
    let module = translate_hull_program_with_origins(&db, &probe_program(&db)).expect("lowering");
    let origins = probe_origins(&module);
    let stamped: Vec<_> = origins.iter().flatten().collect();
    // The second write is stamped with its own range. The first write has no
    // range, and the block around both must not give it its own.
    assert_eq!(stamped, [&format!("s 10 20 {URL}")], "{origins:?}");
    assert!(origins.len() > stamped.len(), "{origins:?}");
}

#[test]
fn origin_is_stamped_only_by_the_lowering_that_is_asked_to() {
    let db = TestDb::default();
    let program = probe_program(&db);
    let plain = translate_hull_program(&db, &program).expect("lowering");
    assert!(probe_origins(&plain).iter().all(Option::is_none));
    let stamped = translate_hull_program_with_origins(&db, &program).expect("lowering");
    assert!(probe_origins(&stamped).iter().any(Option::is_some));
}

/// A binding that name resolution records: where it is visible, and the syntax
/// that is evaluated before it is introduced. Byte offsets in the file.
struct Scoped {
    name: String,
    scope: (u32, u32),
    introduced_after: (u32, u32),
}

fn contains(outer: (u32, u32), inner: (u32, u32)) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

/// The bindings of every function body of every file of the program, by the
/// file's url, as the language server obtains them, plus inline-assembly `let`
/// declarations (which shadow outer Solcore bindings for the rest of their Yul
/// block).
fn scoped_bindings(db: &'static TestDb, table: &SourceTable) -> BTreeMap<String, Vec<Scoped>> {
    fn range(db: &TestDb, span: Span<'_>) -> (u32, u32) {
        let absolute = span.resolve_to_absolute(db);
        (absolute.start.as_u32(), absolute.end.as_u32())
    }
    fn walk_yul<'db>(
        db: &'db TestDb,
        stmts: &[YulStmt<'db>],
        block_scope: (u32, u32),
        out: &mut Vec<Scoped>,
    ) {
        for stmt in stmts {
            match &stmt.kind {
                YulStmtKind::Let { names, .. } => {
                    let introduced_after = range(db, stmt.span);
                    for name in names {
                        out.push(Scoped {
                            name: ident_text(db, name),
                            scope: block_scope,
                            introduced_after,
                        });
                    }
                }
                YulStmtKind::Block(inner) => walk_yul(db, inner, range(db, stmt.span), out),
                YulStmtKind::If { body, .. } => walk_yul(db, body, range(db, stmt.span), out),
                YulStmtKind::For {
                    init, post, body, ..
                } => {
                    let loop_scope = range(db, stmt.span);
                    walk_yul(db, init, loop_scope, out);
                    let post_scope = post.first().zip(post.last()).map_or(loop_scope, |(a, b)| {
                        (range(db, a.span).0, range(db, b.span).1)
                    });
                    walk_yul(db, post, post_scope, out);
                    let body_scope = body.first().zip(body.last()).map_or(loop_scope, |(a, b)| {
                        (range(db, a.span).0, range(db, b.span).1)
                    });
                    walk_yul(db, body, body_scope, out);
                }
                YulStmtKind::Switch { cases, default, .. } => {
                    for case in cases {
                        let case_scope = case
                            .body
                            .first()
                            .zip(case.body.last())
                            .map_or(block_scope, |(a, b)| {
                                (range(db, a.span).0, range(db, b.span).1)
                            });
                        walk_yul(db, &case.body, case_scope, out);
                    }
                    if let Some(default) = default {
                        let default_scope = default
                            .first()
                            .zip(default.last())
                            .map_or(block_scope, |(a, b)| {
                                (range(db, a.span).0, range(db, b.span).1)
                            });
                        walk_yul(db, default, default_scope, out);
                    }
                }
                YulStmtKind::FunctionDef { .. }
                | YulStmtKind::Assign { .. }
                | YulStmtKind::Expr(_)
                | YulStmtKind::Leave
                | YulStmtKind::Break
                | YulStmtKind::Continue
                | YulStmtKind::Error => {}
            }
        }
    }
    fn walk_body<'db>(db: &'db TestDb, body: FuncBody<'db>, out: &mut Vec<Scoped>) {
        for (_, stmt) in body.stmts(db).iter() {
            if let HirStmtKind::Assembly { body: yul } = &stmt.kind {
                walk_yul(db, yul, range(db, stmt.span), out);
            }
        }
        for (_, expr) in body.exprs(db).iter() {
            if let HirExprKind::Lambda { body, .. } = &expr.kind {
                walk_body(db, *body, out);
            }
        }
    }
    let mut by_url = BTreeMap::<String, Vec<Scoped>>::new();
    for (_, url, file) in table.entries() {
        let module = parse_file_to_hir(db, file).module(db);
        let entry = by_url.entry(url.to_owned()).or_default();
        for body in hir::nameres::resolve_module(db, module).bodies {
            for binding in body.scoped_bindings {
                entry.push(Scoped {
                    name: binding.name,
                    scope: range(db, binding.scope),
                    introduced_after: range(db, binding.introduced_after),
                });
            }
            for expr in body.exprs {
                walk_body(db, expr.body, entry);
            }
        }
    }
    by_url
}

/// The text range of every lambda expression of every file of the program, by
/// the file's url. A lambda is lowered to a function of its own, whose frame
/// holds its parameters, its own locals and what it captures, so the bindings
/// of the enclosing function that name resolution makes visible inside it are
/// not all in the frame.
fn lambda_spans(db: &'static TestDb, table: &SourceTable) -> BTreeMap<String, Vec<(u32, u32)>> {
    fn walk<'db>(db: &'db TestDb, body: FuncBody<'db>, found: &mut Vec<(u32, u32)>) {
        for (_, expr) in body.exprs(db).iter() {
            if let HirExprKind::Lambda { body, .. } = &expr.kind {
                let range = expr.span.resolve_to_absolute(db);
                found.push((range.start.as_u32(), range.end.as_u32()));
                walk(db, *body, found);
            }
        }
    }
    let mut by_url = BTreeMap::<String, Vec<(u32, u32)>>::new();
    for (_, url, file) in table.entries() {
        let module = parse_file_to_hir(db, file).module(db);
        let mut found = Vec::new();
        for map in hir::nameres::resolve_module(db, module).bodies {
            for expr in map.exprs {
                walk(db, expr.body, &mut found);
            }
        }
        found.sort();
        found.dedup();
        by_url.insert(url.to_owned(), found);
    }
    by_url
}

/// Name resolution is the authority on what is in scope. Lowering tags every
/// instruction with the bindings visible before it (`PcRange.debug.tag`), and the
/// program's debug tables say what each binding is. Every binding listed for the
/// statement that made the instruction, and not declared in another function that
/// specialization inlined here, must be one that name resolution makes visible at
/// the statement, and the innermost of its name. The converse also holds: every
/// binding that name resolution makes visible at the statement (the innermost of
/// its name, written in the function that holds the statement and not in an
/// enclosing function of a lambda) and that has a binder is in the tag. Each
/// fixture must list at least a stated number of locals, so that a lowering that
/// lists nothing cannot pass.
#[test]
fn origin_listed_locals_follow_name_resolution() {
    run_in_large_stack(|| {
        let cases = FIXTURES
            .into_iter()
            .map(|name| {
                let name = format!("tests/e2e/{name}");
                let lowered = lower_case(&name);
                (name, MIN_E2E, lowered)
            })
            .chain(ethdebug_fixtures().into_iter().map(|name| {
                let short = name.trim_start_matches("tests/ethdebug/");
                let minimum = MINIMUM_LISTINGS
                    .iter()
                    .find(|(fixture, _)| *fixture == short)
                    .unwrap_or_else(|| panic!("{name} needs a minimum in MINIMUM_LISTINGS"))
                    .1;
                let lowered = lower_case(&name);
                (name, minimum, lowered)
            }))
            .chain(
                EXTRA_LISTINGS
                    .into_iter()
                    .map(|(name, minimum)| (name.to_owned(), minimum, lower_case(name))),
            );
        for (name, minimum, (db, program)) in cases {
            let table = SourceTable::from_program(db, &program);
            let resolved = scoped_bindings(db, &table);
            let lambdas = lambda_spans(db, &table);
            let binders: Vec<_> = program
                .debug
                .binders
                .iter()
                .map(|binder| {
                    let declaration = binder.declaration.resolve_to_absolute(db);
                    let function = binder.function.resolve_to_absolute(db);
                    (
                        binder.name.clone(),
                        declaration.file.url(db).as_str().to_owned(),
                        (declaration.start.as_u32(), declaration.end.as_u32()),
                        function.file.url(db).as_str().to_owned(),
                        (function.start.as_u32(), function.end.as_u32()),
                    )
                })
                .collect();
            let (mut ranges, mut listings, mut innermost_shadowing) = (0, 0, 0);
            let (mut required, mut without_binder) = (0, 0);
            for object in compiled(&name, OptLevel::O0, true).iter() {
                for section in [Some(&object.init), object.runtime.as_ref()]
                    .into_iter()
                    .flatten()
                {
                    for range in &section.map {
                        let (Ok(stamp), Some(tag)) = (&range.origin, &range.debug.tag) else {
                            continue;
                        };
                        let origin = ResolvedOrigin::parse(stamp).expect("an origin");
                        if origin.generated.is_some() {
                            continue;
                        }
                        ranges += 1;
                        let statement = (origin.start, origin.end);
                        // Of several bindings of one name, the one bound last.
                        let mut seen = BTreeSet::new();
                        for &id in tag.before.iter().rev() {
                            let (binding, url, declaration, function_url, function) =
                                &binders[id as usize];
                            if !seen.insert(binding.clone()) {
                                innermost_shadowing += 1;
                                continue;
                            }
                            if *function_url != origin.url || !contains(*function, statement) {
                                continue;
                            }
                            let in_nested_lambda = lambdas
                                .get(&origin.url)
                                .into_iter()
                                .flatten()
                                .any(|&lambda| {
                                    contains(*function, lambda)
                                        && lambda != *function
                                        && contains(lambda, statement)
                                });
                            if in_nested_lambda {
                                continue;
                            }
                            assert_eq!(*url, origin.url, "{name}: `{binding}`");
                            let bindings = &resolved[url];
                            // The statement introduces it before its own range starts,
                            // except for the loop whose initializer declares it: the
                            // loop's condition and back edge are made by the whole
                            // `for` statement, which starts before the binding does and
                            // is exactly its scope.
                            let visible = |candidate: &&Scoped| {
                                candidate.name == *binding
                                    && contains(candidate.scope, statement)
                                    && (candidate.introduced_after.1 <= statement.0
                                        || candidate.scope == statement)
                            };
                            let found: Vec<_> = bindings
                                .iter()
                                .filter(|candidate| {
                                    candidate.name == *binding
                                        && contains(candidate.introduced_after, *declaration)
                                })
                                .collect();
                            let [found] = found[..] else {
                                panic!(
                                    "{name}: `{binding}` at {declaration:?} matches {} bindings",
                                    found.len()
                                );
                            };
                            assert!(
                                visible(&found),
                                "{name}: `{binding}` at {declaration:?} is listed for a statement at {statement:?} of {} where it is not visible (scope {:?}, introduced after {:?})",
                                origin.url,
                                found.scope,
                                found.introduced_after
                            );
                            let later = bindings
                                .iter()
                                .filter(visible)
                                .any(|other| other.introduced_after.1 > found.introduced_after.1);
                            assert!(
                                !later,
                                "{name}: `{binding}` at {declaration:?} is shadowed at {statement:?}"
                            );
                            listings += 1;
                        }
                        // The converse. Every binding that name resolution makes
                        // visible at the statement, the innermost of its name, is
                        // in the tag, unless it has no binder: a binding that
                        // exists only at compile time (a `comptime` value or a
                        // function value) is erased before the program is made.
                        // A binding is looked for only in the function whose text
                        // holds the statement, as lowering tags the bindings of the
                        // frame, and the code of a function that specialization
                        // inlined into another has the other function's. The tag
                        // of a jump is complete too; the listing of the program
                        // leaves a jump out (see `debug/locals.rs`), which is
                        // decided after the tag and is not what is checked here.
                        let listed: Vec<(&String, (u32, u32))> = tag
                            .before
                            .iter()
                            .map(|&id| (&binders[id as usize].0, binders[id as usize].2))
                            .collect();
                        let visible_here = |candidate: &&Scoped| {
                            contains(candidate.scope, statement)
                                && (candidate.introduced_after.1 <= statement.0
                                    || candidate.scope == statement)
                        };
                        let in_scope: Vec<&Scoped> = resolved
                            .get(&origin.url)
                            .into_iter()
                            .flatten()
                            .filter(visible_here)
                            .collect();
                        for candidate in &in_scope {
                            let innermost = in_scope
                                .iter()
                                .filter(|other| other.name == candidate.name)
                                .all(|other| {
                                    other.introduced_after.1 <= candidate.introduced_after.1
                                });
                            // Declared outside a lambda that holds the statement: the
                            // frame of the lambda has it only when it is captured, and
                            // a captured variable is not listed (see
                            // `a_lambda_lists_its_parameter_and_not_a_variable_it_captures`).
                            let outside_lambda = lambdas
                                .get(&origin.url)
                                .into_iter()
                                .flatten()
                                .any(|&lambda| {
                                    contains(lambda, statement)
                                        && !contains(lambda, candidate.introduced_after)
                                });
                            if !innermost || outside_lambda {
                                continue;
                            }
                            let declared: Vec<_> = binders
                                .iter()
                                .filter(|binder| {
                                    binder.0 == candidate.name
                                        && binder.1 == origin.url
                                        && contains(candidate.introduced_after, binder.2)
                                        && binder.3 == origin.url
                                        && contains(binder.4, statement)
                                })
                                .collect();
                            if declared.is_empty() {
                                without_binder += 1;
                                continue;
                            }
                            required += 1;
                            assert!(
                                declared.iter().any(|binder| listed
                                    .iter()
                                    .any(|(name, declaration)| **name == binder.0
                                        && *declaration == binder.2)),
                                "{name}: `{}` is visible at the statement at {statement:?} of {} (scope {:?}, introduced after {:?}) and is not listed",
                                candidate.name,
                                origin.url,
                                candidate.scope,
                                candidate.introduced_after
                            );
                        }
                    }
                }
            }
            println!(
                "{name}: {ranges} statement ranges, {listings} locals checked, {required} visible bindings required in a tag ({without_binder} have no binder), {innermost_shadowing} shadowed entries skipped"
            );
            assert!(
                listings >= minimum && required >= minimum,
                "{name}: {listings} locals listed and {required} required, at least {minimum} of each expected"
            );
        }
    });
}

/// The condition of an `if` and its branches are located at the condition. The
/// jumps that leave an arm have no location: the range of the whole `if` also
/// covers the arms, and the debugger would show the `if` again after them.
#[test]
fn origin_locates_the_condition_of_an_if_and_leaves_the_jumps_out_of_its_arms_unmapped() {
    run_in_large_stack(|| {
        let case = BRANCHES_FIXTURE;
        let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(repo.join(case).join("main.sol")).unwrap();
        // The needles below span lines, which have `\n` line ends.
        // `crates/sonatina/tests/fixtures/origin/.gitattributes` keeps a
        // checkout from adding `\r`.
        assert!(!text.contains('\r'), "{case} has CRLF line ends");
        let offset = |needle: &str| text.find(needle).unwrap();
        let whole_if_else = offset("if (x == uint256(1))")..offset("\n        if (r ==");
        let whole_if = offset("if (r == uint256(11))")..offset("\n        return r;");
        let pick = offset("function pick")..text.len();
        let objects = compiled(case, OptLevel::O0, true);
        let [object] = &objects[..] else {
            panic!("one object")
        };
        let runtime = object.runtime.as_ref().expect("a runtime section");

        // What each range of the runtime code is attributed to: its source text,
        // `-` for no origin and `generated` for code the compiler made.
        let attributions: Vec<(Option<std::ops::Range<usize>>, &str)> = runtime
            .map
            .iter()
            .map(|range| {
                let Ok(stamp) = &range.origin else {
                    return (None, "-");
                };
                let origin = ResolvedOrigin::parse(stamp).unwrap();
                if origin.generated.is_some() || !origin.url.ends_with("/branches/main.sol") {
                    return (None, "generated");
                }
                let span = origin.start as usize..origin.end as usize;
                let slice = &text[span.clone()];
                (Some(span), slice)
            })
            .collect();
        for (span, slice) in &attributions {
            assert!(
                span.as_ref()
                    .is_none_or(|span| *span != whole_if_else && *span != whole_if),
                "an instruction is attributed to a whole `if`: {slice}"
            );
        }

        // The ranges of `pick`, with repeats merged.
        let first = attributions
            .iter()
            .position(|(span, _)| span.as_ref().is_some_and(|span| pick.contains(&span.start)))
            .expect("pick has source ranges");
        let last = attributions
            .iter()
            .rposition(|(span, _)| span.as_ref().is_some_and(|span| pick.contains(&span.start)))
            .unwrap();
        let mut sequence: Vec<&str> = Vec::new();
        for (_, slice) in &attributions[first..=last] {
            if sequence.last() != Some(slice) {
                sequence.push(slice);
            }
        }
        // The condition and its branch, an arm, and an unmapped jump out of the
        // arm; the `else` arm is entered by a second test of the condition. The
        // `if` without an `else` ends in two unmapped jumps. The `+` of an arm is a
        // call, which carries the range of the call expression, `r + uint256(10)`,
        // not that of the assignment around it.
        assert_eq!(
            sequence,
            [
                "x == uint256(1)",
                "r + uint256(10)",
                "-",
                "x == uint256(1)",
                "r + uint256(20)",
                "-",
                "r == uint256(11)",
                "r + uint256(1)",
                "-",
                "r == uint256(11)",
                "-",
                "return r;"
            ]
        );
    });
}

/// The text range of every `if` statement of every file of the program, by the
/// file's url, including those in lambda bodies.
fn if_spans(db: &'static TestDb, table: &SourceTable) -> BTreeMap<String, Vec<(u32, u32)>> {
    fn walk<'db>(db: &'db TestDb, body: FuncBody<'db>, found: &mut Vec<(u32, u32)>) {
        for (_, stmt) in body.stmts(db).iter() {
            if matches!(stmt.kind, HirStmtKind::If { .. }) {
                let range = stmt.span.resolve_to_absolute(db);
                found.push((range.start.as_u32(), range.end.as_u32()));
            }
        }
        for (_, expr) in body.exprs(db).iter() {
            if let HirExprKind::Lambda { body, .. } = &expr.kind {
                walk(db, *body, found);
            }
        }
    }
    let mut by_url = BTreeMap::<String, Vec<(u32, u32)>>::new();
    for (_, url, file) in table.entries() {
        let module = parse_file_to_hir(db, file).module(db);
        let mut found = Vec::new();
        for map in hir::nameres::resolve_module(db, module).bodies {
            for expr in map.exprs {
                walk(db, expr.body, &mut found);
            }
        }
        found.sort();
        found.dedup();
        by_url.insert(url.to_owned(), found);
    }
    by_url
}

/// No instruction is attributed to the range of a whole `if` statement, which
/// covers the arms: the debugger would show the `if` again after each arm. The
/// condition is the range of the `if` itself, and the jumps out of the arms have
/// none. Checked on every `if` of every program of the corpus, including those of
/// library code, `else if` chains and lambdas.
#[test]
fn origin_never_attributes_code_to_a_whole_if_statement() {
    run_in_large_stack(|| {
        let cases = FIXTURES
            .into_iter()
            .map(|name| {
                let name = format!("tests/e2e/{name}");
                let lowered = lower_case(&name);
                (name, lowered)
            })
            .chain(ethdebug_fixtures().into_iter().map(|name| {
                let lowered = lower_case(&name);
                (name, lowered)
            }))
            .chain([BRANCHES_FIXTURE].map(|name| (name.to_owned(), lower_case(name))));
        let (mut ifs, mut ranges) = (0, 0);
        for (name, (db, program)) in cases {
            let table = SourceTable::from_program(db, &program);
            let spans = if_spans(db, &table);
            ifs += spans.values().map(Vec::len).sum::<usize>();
            for object in compiled(&name, OptLevel::O0, true).iter() {
                for section in [Some(&object.init), object.runtime.as_ref()]
                    .into_iter()
                    .flatten()
                {
                    for range in &section.map {
                        let Ok(stamp) = &range.origin else { continue };
                        let origin = ResolvedOrigin::parse(stamp).expect("an origin");
                        if origin.generated.is_some() {
                            continue;
                        }
                        ranges += 1;
                        let at = (origin.start, origin.end);
                        assert!(
                            !spans.get(&origin.url).is_some_and(|ifs| ifs.contains(&at)),
                            "{name}: code is attributed to the whole `if` at {at:?} of {}",
                            origin.url
                        );
                    }
                }
            }
        }
        println!("{ifs} `if` statements, {ranges} attributed ranges");
        assert!(ifs >= 200 && ranges >= 8000, "{ifs} ifs, {ranges} ranges");
    });
}

/// The tests of a `match` are located at the patterns of its alternatives, the
/// payload reads and bindings at the patterns they belong to, and the jumps
/// that leave an arm have no location: the range of the whole `match` also
/// covers the arms, and the debugger would show the `match` again after them.
#[test]
fn origin_locates_the_tests_of_a_match_at_patterns_and_leaves_its_arm_exits_unmapped() {
    run_in_large_stack(|| {
        let case = "crates/hull/tests/fixtures/regressions/locations/match_positions";
        let (db, program) = lower_case(case);
        let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(repo.join(case).join("main.sol")).unwrap();
        let objects = compiled(case, OptLevel::O0, true);
        let [object] = &objects[..] else {
            panic!("one object")
        };
        let runtime = object.runtime.as_ref().expect("a runtime section");

        // What each range of the runtime code is attributed to: its source text,
        // `-` for no origin and `generated` for code the compiler made.
        let attributions: Vec<(Option<std::ops::Range<usize>>, &str)> = runtime
            .map
            .iter()
            .map(|range| {
                let Ok(stamp) = &range.origin else {
                    return (None, "-");
                };
                let origin = ResolvedOrigin::parse(stamp).unwrap();
                if origin.generated.is_some() || !origin.url.ends_with("/match_positions/main.sol")
                {
                    return (None, "generated");
                }
                let span = origin.start as usize..origin.end as usize;
                let slice = &text[span.clone()];
                (Some(span), slice)
            })
            .collect();
        let offset = |needle: &str| text.find(needle).unwrap();

        // The ranges of the source `match` statements, their scrutinees and
        // patterns in the fixture.
        let table = SourceTable::from_program(db, &program);
        let ranges = match_ranges(db, &table);
        let (_, found) = ranges
            .iter()
            .find(|(url, _)| url.ends_with("/match_positions/main.sol"))
            .expect("the fixture is a source of the program");
        assert_eq!(found.statements.len(), 19, "{:?}", found.statements);

        // No instruction is attributed to the range of a whole `match`.
        for (span, slice) in &attributions {
            assert!(
                span.as_ref().is_none_or(|span| !found
                    .statements
                    .contains(&(span.start as u32, span.end as u32))),
                "an instruction is attributed to a whole `match`: {slice}"
            );
        }
        // The same when the code is optimized.
        let optimized = compiled(case, OptLevel::O2, true);
        let [optimized] = &optimized[..] else {
            panic!("one object")
        };
        let runtime_o2 = optimized.runtime.as_ref().expect("a runtime section");
        let mut at_patterns = 0;
        for range in &runtime_o2.map {
            let Ok(stamp) = &range.origin else { continue };
            let origin = ResolvedOrigin::parse(stamp).unwrap();
            if origin.generated.is_some() || !origin.url.ends_with("/match_positions/main.sol") {
                continue;
            }
            let at = (origin.start, origin.end);
            assert!(
                !found.statements.contains(&at),
                "O2: code is attributed to a whole `match`: {}",
                &text[at.0 as usize..at.1 as usize]
            );
            at_patterns += usize::from(
                found
                    .patterns
                    .iter()
                    .any(|pat| pat.0 <= at.0 && at.1 <= pat.1),
            );
        }
        assert!(at_patterns > 0, "O2: nothing is attributed to a pattern");

        // The text of `function`, up to the next function of the fixture.
        let function_text = |function: &str| {
            let start = offset(&format!("function {function}("));
            let end = text[start + 1..]
                .find("    function ")
                .map_or(text.len(), |at| start + 1 + at);
            start..end
        };
        let functions = [
            "payload",
            "exits",
            "three",
            "wild",
            "pair",
            "nested",
            "call",
            "word_cases",
            "lead",
            "lead_words",
            "trailing",
            "two_vars",
            "whole",
            "inside",
            "dead",
            "dead_words",
            "both",
            "reversed",
        ];

        // Each conditional jump that a function with a `match` contains is a
        // test. It has an origin, which is a pattern of the same function.
        let mut branches = 0;
        for (range, (span, slice)) in runtime.map.iter().zip(&attributions) {
            let is_branch =
                range.end - range.start == 1 && runtime.bytes[range.start as usize] == 0x57;
            let name = functions.iter().find(|name| {
                range.debug.func.contains(&format!(
                    "_5fMatchPositions_5f{}_5fd",
                    name.replace('_', "_5f")
                ))
            });
            let (true, Some(name)) = (is_branch, name) else {
                continue;
            };
            branches += 1;
            let span = span
                .as_ref()
                .unwrap_or_else(|| panic!("a test of `{name}` has no origin ({slice})"));
            assert!(
                function_text(name).contains(&span.start)
                    && found
                        .patterns
                        .iter()
                        .any(|pat| pat.0 as usize <= span.start && span.end <= pat.1 as usize),
                "a branch of `{name}` is attributed to {slice:?}, which is not a pattern of it"
            );
        }
        println!("{branches} tests in the functions of the fixture");
        assert_eq!(branches, BRANCHES, "tests of the fixture");

        // The attributions of the ranges inside `function`, with repeats merged.
        let sequence = |function: &str| -> Vec<&str> {
            let (start, end) = (function_text(function).start, function_text(function).end);
            let inside = |span: &Option<std::ops::Range<usize>>| {
                span.as_ref()
                    .is_some_and(|span| (start..end).contains(&span.start))
            };
            let first = attributions
                .iter()
                .position(|(span, _)| inside(span))
                .unwrap();
            let last = attributions
                .iter()
                .rposition(|(span, _)| inside(span))
                .unwrap();
            let mut sequence: Vec<&str> = Vec::new();
            for (_, slice) in &attributions[first..=last] {
                if sequence.last() != Some(slice) {
                    sequence.push(slice);
                }
            }
            sequence
        };
        // The attribution of each function, the tests and what each is at. Each
        // test and its branch are at the pattern of its alternative (the `-` in
        // a test is code that Sonatina adds to the test of a constructor, which
        // has no origin). Each arm that does not return is followed by an
        // unmapped jump out of it, so that the `match` does not show again
        // after an arm. The unmapped `-` before the next test is the jump to it.
        let expected: [(&str, &[&str]); 18] = [
            (
                "payload",
                &[
                    "pick(n)",
                    "Opt.None",
                    "-",
                    "Opt.None",
                    "return uint256(1);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "x + uint256(2)",
                    "return x + uint256(2);",
                ],
            ),
            (
                "exits",
                &[
                    "pick(n)",
                    "Opt.None",
                    "-",
                    "Opt.None",
                    "r + uint256(1)",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "r + x",
                    "-",
                    "return r;",
                ],
            ),
            // Three constructors: the test that enters the other two is the
            // failure of the first test and stays at its pattern; the two
            // inside are at their own.
            (
                "three",
                &[
                    "shade(n)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return uint256(10);",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "Color.Green",
                    "return uint256(20);",
                    "-",
                    "Color.Blue",
                    "return uint256(30);",
                ],
            ),
            // The wildcard serves the two constructors that no arm names.
            (
                "wild",
                &[
                    "shade(n)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return uint256(1);",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "_",
                    "return uint256(2);",
                    "-",
                    "_",
                    "return uint256(2);",
                ],
            ),
            // The test of `Color.Blue` is right of the variable `x` of its arm,
            // which is not bound yet: it is at the patterns of the arm.
            (
                "pair",
                &[
                    "pick(n)",
                    "shade(m)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return uint256(3);",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "_",
                    "return uint256(4);",
                    "-",
                    "Opt.Some(x), Color.Blue",
                    "_",
                    "-",
                    "_",
                    "return uint256(4);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                ],
            ),
            (
                "nested",
                &[
                    "pick(n)",
                    "shade(m)",
                    "Opt.None",
                    "-",
                    "Opt.None",
                    "return uint256(6);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return x;",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "_",
                    "return uint256(5);",
                    "-",
                    "_",
                    "return uint256(5);",
                ],
            ),
            (
                "call",
                &[
                    "pick(n)",
                    "Opt.None",
                    "-",
                    "Opt.None",
                    "return uint256(7);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                ],
            ),
            (
                "word_cases",
                &[
                    "Typedef.rep(n)",
                    "0",
                    "return uint256(8);",
                    "-",
                    "7",
                    "return uint256(9);",
                    "-",
                    "return uint256(10);",
                ],
            ),
            // The first arm leaves the colour unconstrained and the arms after
            // it name the constructors: each test is at the arm that names the
            // constructor, and the tests of the option inside are at the arm
            // that serves them.
            (
                "lead",
                &[
                    "shade(n)",
                    "pick(m)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "_",
                    "-",
                    "_",
                    "return uint256(1);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "Color.Green",
                    "_",
                    "-",
                    "_",
                    "return uint256(2);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                    "-",
                    "Color.Blue",
                    "_",
                    "-",
                    "_",
                    "return uint256(3);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                ],
            ),
            (
                "lead_words",
                &[
                    "Typedef.rep(n)",
                    "pick(m)",
                    "0",
                    "_",
                    "-",
                    "_",
                    "return uint256(1);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                    "-",
                    "1",
                    "_",
                    "-",
                    "_",
                    "return uint256(2);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                    "-",
                    "_",
                    "-",
                    "_",
                    "return uint256(3);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "return x;",
                ],
            ),
            // The wildcard serves `Color.Red` and `Color.Green`, which no arm
            // names; `Color.Blue` is tested at its own arm.
            (
                "trailing",
                &[
                    "shade(n)",
                    "_",
                    "-",
                    "_",
                    "return uint256(2);",
                    "-",
                    "_",
                    "-",
                    "_",
                    "return uint256(2);",
                    "-",
                    "Color.Blue",
                    "return uint256(1);",
                ],
            ),
            // One constructor: nothing is tested, and the bindings of the two
            // variables make no instruction.
            ("two_vars", &["return uint256(11);"]),
            // A variable arm serves the constructors that no arm names, so their
            // tests are at the variable, which is bound at its own text. The test
            // that enters both stays at the pattern of the test that failed.
            (
                "whole",
                &[
                    "shade(n)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return uint256(1);",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "other",
                    "return uint256(2);",
                    "-",
                    "other",
                    "return uint256(2);",
                ],
            ),
            // Patterns inside a pattern: the test of `Opt.None` is right of the
            // variable `x`, so it is at the patterns of the arm.
            (
                "inside",
                &[
                    "pick(n)",
                    "pick(m)",
                    "let t = Two.Two(pick(n), pick(m));",
                    "_",
                    "-",
                    "_",
                    "return uint256(12);",
                    "-",
                    "Opt.Some(x)",
                    "-",
                    "Opt.Some(x)",
                    "Two.Two(Opt.Some(x), Opt.None)",
                    "-",
                    "Two.Two(Opt.Some(x), Opt.None)",
                    "return x;",
                    "-",
                    "_",
                    "-",
                    "_",
                    "return uint256(12);",
                ],
            ),
            // An arm after a catch-all arm is never reached: the tests that the
            // catch-all serves are at it, and nothing is at `Color.Blue`, `7` or
            // the arms that follow.
            (
                "dead",
                &[
                    "shade(n)",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "return uint256(1);",
                    "-",
                    "Color.Red",
                    "-",
                    "Color.Red",
                    "_",
                    "return uint256(2);",
                    "-",
                    "_",
                    "return uint256(2);",
                ],
            ),
            (
                "dead_words",
                &[
                    "Typedef.rep(n)",
                    "0",
                    "return uint256(1);",
                    "-",
                    "_",
                    "return uint256(2);",
                    "-",
                    "return uint256(2);",
                ],
            ),
            // One constructor with two variables that the arm uses: the reads
            // that bind them are at the patterns, and make instructions.
            (
                "both",
                &[
                    "let w = Words.Words(n, m);",
                    "Words.Words(x, y)",
                    "x + y",
                    "return x + y;",
                ],
            ),
            // The option is tested first and each test follows the variable `x` of
            // its arm, so each is at the patterns of its arm; the variables of the
            // first arm are not bound in the order of the text and have no origin.
            (
                "reversed",
                &[
                    "pick(m)",
                    "x, Opt.None",
                    "-",
                    "x, Opt.None",
                    "return x;",
                    "-",
                    "x, Opt.Some(y)",
                    "-",
                    "x, Opt.Some(y)",
                    "-",
                    "x, Opt.Some(y)",
                    "x + y",
                    "return x + y;",
                ],
            ),
        ];
        for (name, attribution) in expected {
            assert_eq!(sequence(name), attribution, "{name}");
        }
    });
}

/// The text ranges of the source `match` statements of a program, of their
/// scrutinees and of the patterns of their arms, by file url, including those in
/// lambda bodies.
#[derive(Default)]
struct MatchRanges {
    statements: Vec<(u32, u32)>,
    scrutinees: Vec<(u32, u32)>,
    patterns: Vec<(u32, u32)>,
}

fn match_ranges(db: &'static TestDb, table: &SourceTable) -> BTreeMap<String, MatchRanges> {
    fn range(db: &TestDb, span: Span<'_>) -> (u32, u32) {
        let range = span.resolve_to_absolute(db);
        (range.start.as_u32(), range.end.as_u32())
    }
    fn walk<'db>(db: &'db TestDb, body: FuncBody<'db>, found: &mut MatchRanges) {
        for (_, stmt) in body.stmts(db).iter() {
            let HirStmtKind::Match { scrutinees, arms } = &stmt.kind else {
                continue;
            };
            found.statements.push(range(db, stmt.span));
            for scrutinee in scrutinees {
                found
                    .scrutinees
                    .push(range(db, body.exprs(db).get(*scrutinee).span));
            }
            for arm in arms {
                let pats: Vec<(u32, u32)> = arm
                    .pats
                    .iter()
                    .map(|pat| range(db, body.pats(db).get(*pat).span))
                    .collect();
                found.patterns.extend(pats.iter().copied());
                // The patterns of an arm together, from the first to the last:
                // the text that its bindings and some of its tests are at.
                if let (Some(first), Some(last)) = (pats.first(), pats.last()) {
                    found.patterns.push((first.0, last.1));
                }
            }
        }
        for (_, expr) in body.exprs(db).iter() {
            if let HirExprKind::Lambda { body, .. } = &expr.kind {
                walk(db, *body, found);
            }
        }
    }
    let mut by_url = BTreeMap::<String, MatchRanges>::new();
    for (_, url, file) in table.entries() {
        let module = parse_file_to_hir(db, file).module(db);
        let mut found = MatchRanges::default();
        for map in hir::nameres::resolve_module(db, module).bodies {
            for expr in map.exprs {
                walk(db, expr.body, &mut found);
            }
        }
        for ranges in [
            &mut found.statements,
            &mut found.scrutinees,
            &mut found.patterns,
        ] {
            ranges.sort();
            ranges.dedup();
        }
        by_url.insert(url.to_owned(), found);
    }
    by_url
}

/// No instruction is attributed to the range of a whole `match` statement, which
/// covers its arms: the debugger would show the `match` again at each step. Its
/// tests and bindings are at patterns, and the jumps out of its arms have no
/// origin. Measured over the programs of the `if` tests, at each optimization
/// level, counting the ranges of the pc map (one per instruction) by what they
/// are attributed to; the counts are printed.
#[test]
fn origin_never_attributes_code_to_a_whole_match_statement() {
    run_in_large_stack(|| {
        #[derive(Default, Debug)]
        struct Counts {
            statements: usize,
            scrutinees: usize,
            patterns: usize,
            unmapped: usize,
            other: usize,
            generated: usize,
            matches: usize,
        }
        // The programs of the `if` tests, and then the fixtures of
        // `tests/ethdebug` with `match_positions`. Each group is counted at each
        // level.
        let groups: [(&str, Vec<String>); 2] = [
            (
                "if tests",
                FIXTURES
                    .into_iter()
                    .map(|name| format!("tests/e2e/{name}"))
                    .collect(),
            ),
            (
                "ethdebug fixtures and match_positions",
                ethdebug_fixtures()
                    .into_iter()
                    .chain([MATCH_POSITIONS.to_owned()])
                    .collect(),
            ),
        ];
        for (group, programs) in &groups {
            let mut counts = [Counts::default(), Counts::default()];
            for name in programs {
                let (db, program) = lower_case(name);
                let table = SourceTable::from_program(db, &program);
                let ranges = match_ranges(db, &table);
                for (level, counts) in LEVELS.into_iter().zip(&mut counts) {
                    counts.matches += ranges
                        .values()
                        .map(|found| found.statements.len())
                        .sum::<usize>();
                    for object in compiled(name, level, true).iter() {
                        for section in [Some(&object.init), object.runtime.as_ref()]
                            .into_iter()
                            .flatten()
                        {
                            for range in &section.map {
                                let Ok(stamp) = &range.origin else {
                                    counts.unmapped += 1;
                                    continue;
                                };
                                let origin = ResolvedOrigin::parse(stamp).expect("an origin");
                                if origin.generated.is_some() {
                                    counts.generated += 1;
                                    continue;
                                }
                                let at = (origin.start, origin.end);
                                let Some(found) = ranges.get(&origin.url) else {
                                    counts.other += 1;
                                    continue;
                                };
                                if found.statements.contains(&at) {
                                    counts.statements += 1;
                                } else if found.scrutinees.contains(&at) {
                                    counts.scrutinees += 1;
                                } else if found
                                    .patterns
                                    .iter()
                                    .any(|pat| pat.0 <= at.0 && at.1 <= pat.1)
                                {
                                    counts.patterns += 1;
                                } else {
                                    counts.other += 1;
                                }
                            }
                        }
                    }
                }
            }
            for (level, counts) in LEVELS.into_iter().zip(&counts) {
                println!("match attribution of the {group} at {level:?}: {counts:?}");
            }
            for (level, counts) in LEVELS.into_iter().zip(&counts) {
                assert_eq!(
                    counts.statements, 0,
                    "{group} {level:?}: code is attributed to a whole `match`"
                );
                // A count that is zero because nothing was measured would pass.
                assert!(
                    counts.matches > 0 && counts.patterns > 0 && counts.unmapped > 0,
                    "{group} {level:?}: {counts:?}"
                );
            }
        }
    });
}

/// The function families that the compiler generates, as the infix of a function
/// name and the reason the listing gives the whole family.
const GENERATED_FAMILIES: [(&str, &str); 6] = [
    ("__strlit_", "literal"),
    ("__revertlit_", "literal"),
    ("struct_get_", "derived"),
    ("struct_set_", "derived"),
    ("copy_arguments_for_constructor_", "entry"),
    ("__dispatch", "function-choice"),
];

/// Fixtures of other suites that contain functions of the families that the
/// corpus above does not: struct field accessors, revert messages, string
/// literals and the dispatcher of a join of function values.
const EXTRA_FAMILY_FIXTURES: [&str; 4] = [
    "tests/e2e/struct-load-once",
    "crates/hull/tests/fixtures/regressions/strings/nested_revert_literal",
    "crates/hull/tests/fixtures/regressions/strings/objectless_string_materializer",
    "crates/hull/tests/fixtures/regressions/locations/function_choice",
];

/// Every function of a generated family, in every program of the corpus, has the
/// family's generated reason, and so has each of its statements: no use of a
/// shared helper owns it. A family that no program of the corpus contains is not
/// checked, so the corpus must contain each of them at least once.
#[test]
fn origin_marks_every_function_of_a_generated_family_in_every_fixture() {
    run_in_large_stack(|| {
        let cases = FIXTURES
            .into_iter()
            .map(|name| (name.to_owned(), lower_fixture(name)))
            .chain(ethdebug_fixtures().into_iter().map(|name| {
                let lowered = lower_case(&name);
                (name, lowered)
            }))
            .chain(EXTRA_FAMILY_FIXTURES.map(|name| (name.to_owned(), lower_case(name))));
        let mut seen = [0usize; GENERATED_FAMILIES.len()];
        for (name, (db, program)) in cases {
            let listing = hull::origin_listing(db, &program);
            let lines: Vec<&str> = listing.lines().collect();
            let indent = |line: &str| line.len() - line.trim_start().len();
            for (at, line) in lines.iter().enumerate() {
                let Some(header) = line.trim_start().strip_prefix("fn ") else {
                    continue;
                };
                let function = header.split_whitespace().next().unwrap();
                let Some(family) = GENERATED_FAMILIES
                    .iter()
                    .position(|(infix, _)| function.contains(infix))
                else {
                    continue;
                };
                seen[family] += 1;
                let marker = format!(" gen {} ", GENERATED_FAMILIES[family].1);
                assert!(line.contains(&marker), "{name}: {line}");
                let statements: Vec<&&str> = lines[at + 1..]
                    .iter()
                    .take_while(|next| indent(next) > indent(line))
                    .filter(|next| next.trim_start().starts_with("S "))
                    .collect();
                assert!(
                    !statements.is_empty(),
                    "{name}: {function} has no statement"
                );
                for statement in statements {
                    assert!(statement.contains(&marker), "{name}: {statement}");
                }
            }
        }
        println!("functions per family {seen:?}");
        for (family, count) in GENERATED_FAMILIES.iter().zip(seen) {
            assert!(
                count > 0,
                "no function of the family `{}` in the corpus",
                family.0
            );
        }
    });
}

/// Programs that derive methods for sum types, whose derived functions hold a
/// `match`.
const DERIVING_FIXTURES: [&str; 3] = [
    "tests/e2e/derive-ord",
    "tests/e2e/abi-sum-padding",
    "tests/e2e/storage-adt-abi",
];

/// The `match` of a function that the compiler generated is not source text:
/// every alternative of a `match` that has a generated origin has that origin on
/// its `A` line, and so has every `match` inside it. The parameters of a derived
/// method may carry the span of the class that it derives, so the span of a
/// scrutinee or pattern is not what decides. Returns the number of generated
/// `match`es and of their alternatives.
fn check_generated_alternatives(name: &str, listing: &str) -> (usize, usize) {
    let indent = |line: &str| line.len() - line.trim_start().len();
    let origin = |text: &str| text.split_once(" gen ").map(|(_, rest)| rest.to_owned());
    // The enclosing `S match` lines, by indent, with whether each is generated.
    let mut matches: Vec<(usize, &str, bool)> = Vec::new();
    let (mut generated, mut alternatives) = (0, 0);
    for line in listing.lines() {
        let depth = indent(line);
        matches.retain(|(outer, _, _)| *outer < depth);
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("S match ") {
            let is_generated = origin(&format!(" {rest}")).is_some();
            assert!(
                is_generated || !matches.iter().any(|(_, _, outer)| *outer),
                "{name}: a `match` inside a generated `match` is not generated: {line}"
            );
            generated += usize::from(is_generated);
            matches.push((depth, rest, is_generated));
        } else if let Some(rest) = trimmed.strip_prefix("A ") {
            let Some((_, statement, true)) = matches.last() else {
                continue;
            };
            alternatives += 1;
            assert_eq!(
                origin(rest),
                origin(&format!(" {statement}")),
                "{name}: an alternative of a generated `match`: {line}"
            );
        }
    }
    (generated, alternatives)
}

#[test]
fn origin_gives_the_alternatives_of_a_generated_match_the_generated_origin() {
    run_in_large_stack(|| {
        let cases = FIXTURES
            .into_iter()
            .map(|name| (name.to_owned(), lower_fixture(name)))
            .chain(ethdebug_fixtures().into_iter().map(|name| {
                let lowered = lower_case(&name);
                (name, lowered)
            }))
            .chain(DERIVING_FIXTURES.map(|name| (name.to_owned(), lower_case(name))));
        let (mut generated, mut alternatives) = (0, 0);
        for (name, (db, program)) in cases {
            let listing = hull::origin_listing(db, &program);
            let (matches, found) = check_generated_alternatives(&name, &listing);
            generated += matches;
            alternatives += found;
        }
        println!("{alternatives} alternatives of {generated} generated matches checked");
        assert!(generated > 0, "no generated `match` in the corpus");
        assert!(
            alternatives >= generated,
            "a generated `match` has alternatives"
        );
    });
}

/// Gives the scrutinee, the patterns and the arms of the `match`es that the
/// compiler generated in `stmts`, the statements of a function at `function`, the
/// text `to`. Returns how many `match`es it changed.
fn move_the_parts_of_generated_matches<'db>(
    stmts: &mut [Stmt<'db>],
    function: Span<'db>,
    to: Span<'db>,
) -> usize {
    let mut moved = 0;
    for stmt in stmts {
        // A statement at the span of its generated function is generated.
        let generated = stmt.span == function;
        match &mut stmt.kind {
            StmtKind::Match {
                scrutinee,
                alts,
                condition,
                ..
            } => {
                if generated && condition.0.is_none() {
                    scrutinee.span = to;
                    for alt in alts.iter_mut() {
                        alt.span = to;
                        alt.pat.span = to;
                    }
                    moved += 1;
                }
                for alt in alts.iter_mut() {
                    moved += move_the_parts_of_generated_matches(&mut alt.body, function, to);
                }
            }
            StmtKind::Block(body) => {
                moved += move_the_parts_of_generated_matches(body, function, to);
            }
            StmtKind::For {
                init, post, body, ..
            } => {
                for part in [init, post, body] {
                    moved += move_the_parts_of_generated_matches(part, function, to);
                }
            }
            _ => {}
        }
    }
    moved
}

/// The functions of `program`, those of its objects included.
fn functions_of<'a, 'db>(program: &'a mut Program<'db>) -> Vec<&'a mut Function<'db>> {
    fn of_objects<'a, 'db>(
        objects: &'a mut [hull::Object<'db>],
        found: &mut Vec<&'a mut Function<'db>>,
    ) {
        for object in objects {
            found.extend(object.code.functions.iter_mut());
            of_objects(&mut object.inners, found);
        }
    }
    let mut found: Vec<&mut Function<'db>> = program.functions.iter_mut().collect();
    of_objects(&mut program.objects, &mut found);
    found
}

/// The origins of the instructions of the IR of `program`, the ones that the
/// code generator drops included.
fn ir_origins(db: &'static TestDb, program: &Program<'static>) -> Vec<ResolvedOrigin> {
    let module = translate_hull_program_with_origins(db, program).expect("lowering succeeds");
    let mut found = Vec::new();
    for func in module.funcs() {
        module.func_store.view(func, |function| {
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    if let Some(origin) = function.inst_frontend_origin(inst) {
                        found.push(ResolvedOrigin::parse(origin).expect("an origin"));
                    }
                }
            }
        });
    }
    found
}

/// A `match` of a generated function whose scrutinee, patterns and arms are at
/// the text of another function stays generated: the listing says so, and
/// lowering gives none of its instructions that text. The parameters of a
/// derived method can carry the span of the class that it derives, so these
/// spans are not what makes a `match` generated.
#[test]
fn origin_leaves_a_generated_match_whose_parts_are_elsewhere_to_its_statement() {
    run_in_large_stack(|| {
        let mut moved_in_all = 0;
        for name in DERIVING_FIXTURES {
            let (db, mut program) = lower_case(name);
            // The text of the first function that the source wrote.
            let to = functions_of(&mut program)
                .iter()
                .find(|function| function.generated.is_none())
                .expect("a function of the source")
                .span;
            let foreign = hull::origin::Origin::Source(to)
                .resolve(db)
                .expect("the text of a function");
            let at_foreign = |origins: &[ResolvedOrigin]| {
                origins
                    .iter()
                    .filter(|origin| {
                        origin.generated.is_none()
                            && (origin.url.as_str(), origin.start, origin.end)
                                == (foreign.url.as_str(), foreign.start, foreign.end)
                    })
                    .count()
            };
            let before = at_foreign(&ir_origins(db, &program));

            let mut moved = 0;
            for function in functions_of(&mut program) {
                if function.generated.is_some() {
                    let span = function.span;
                    moved += move_the_parts_of_generated_matches(&mut function.body, span, to);
                }
            }
            moved_in_all += moved;
            let listing = hull::origin_listing(db, &program);
            let (generated, _) = check_generated_alternatives(name, &listing);
            assert!(generated >= moved, "{name}");
            assert_eq!(
                at_foreign(&ir_origins(db, &program)),
                before,
                "{name}: an instruction of a generated `match` has the text of its parts"
            );
        }
        assert!(moved_in_all > 0, "no generated `match` was changed");
    });
}

/// No instruction of the IR, whether or not the code generator keeps it, has the
/// origin of a whole `match`. The `unreachable` that ends a `match` whose arms
/// all leave is one that the byte map does not show, so the map cannot tell.
#[test]
fn origin_gives_no_ir_instruction_the_range_of_a_whole_match() {
    run_in_large_stack(|| {
        let (db, program) = lower_case(MATCH_POSITIONS);
        let table = SourceTable::from_program(db, &program);
        let ranges = match_ranges(db, &table);
        let (_, found) = ranges
            .iter()
            .find(|(url, _)| url.ends_with("/match_positions/main.sol"))
            .expect("the fixture is a source of the program");
        let module = translate_hull_program_with_origins(db, &program).expect("lowering succeeds");
        let (mut instructions, mut unreachable) = (0, 0);
        for func in module.funcs() {
            module.func_store.view(func, |function| {
                for block in function.layout.iter_block() {
                    for inst in function.layout.iter_inst(block) {
                        instructions += 1;
                        let Some(origin) = function.inst_frontend_origin(inst) else {
                            if function.dfg.inst(inst).as_text() == "unreachable" {
                                unreachable += 1;
                            }
                            continue;
                        };
                        let origin = ResolvedOrigin::parse(origin).expect("an origin");
                        if origin.url.ends_with("/match_positions/main.sol") {
                            assert!(
                                !found.statements.contains(&(origin.start, origin.end)),
                                "an instruction has the range of a whole `match`: {:?}",
                                origin
                            );
                        }
                    }
                }
            });
        }
        println!("{instructions} instructions, {unreachable} unreachable without an origin");
        assert!(unreachable > 0, "no `match` ends in an `unreachable`");
    });
}
