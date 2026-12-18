use std::collections::BTreeMap;

use hir::{
    anchor::DefId,
    ast::item::{Item, Module},
};
use nameres::{Db as _, LibraryId, ModuleKey, module_id_from_key};
use parser::parse_file_to_hir;
use solcore_hir_ty::{
    ClassId, DerivedClauseKind, Evidence, Pred, Solution, Ty, TyCtor, UserTyCtor, UserTyCtorKind,
    canonical_goal, solve, trait_env_for_module,
};
use solcore_test_utils::{
    define_frontend_test_db, insert_small_std_generic, load_fixture_case, load_main_source,
    load_reachable_modules, repo_root_from_manifest,
};

define_frontend_test_db!(TestDb, solcore_hir_ty);

fn class_def<'db>(db: &'db TestDb, module: Module<'db>, name: &str) -> DefId<'db> {
    module
        .items(db)
        .iter()
        .find_map(|item| match item {
            Item::ClassDef(class) if class.def_id_value(db).name(db).as_deref() == Some(name) => {
                Some(class.def_id_value(db))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("pragma solcore; class {name}"))
}

fn adt_def<'db>(db: &'db TestDb, module: Module<'db>, name: &str) -> DefId<'db> {
    module
        .items(db)
        .iter()
        .find_map(|item| match item {
            Item::AdtDef(adt) if adt.def_id_value(db).name(db).as_deref() == Some(name) => {
                Some(adt.def_id_value(db))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("pragma solcore; data type {name}"))
}

fn adt_ty<'db>(db: &'db TestDb, module: Module<'db>, name: &str, args: Vec<Ty<'db>>) -> Ty<'db> {
    Ty::named(
        db,
        TyCtor::User(UserTyCtor {
            def: adt_def(db, module, name),
            kind: UserTyCtorKind::Adt,
        }),
        args,
    )
}

fn storage_ty<'db>(db: &'db TestDb, storage_module: Module<'db>, stored: Ty<'db>) -> Ty<'db> {
    adt_ty(db, storage_module, "storage", vec![stored])
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/derived_storage_solver/derives_parameterized_storage_evidence_once", glob: "*.sol")]
fn derives_parameterized_storage_evidence_once(fixture: dir_test::Fixture<&str>) {
    let mut db = TestDb::default();
    let key = load_main_source(&mut db, fixture.content());
    insert_small_std_generic(&mut db);
    let module_id = module_id_from_key(&db, &key);
    let file = db.module_file(module_id).expect("main source file");
    let module = parse_file_to_hir(&db, file).module(&db);
    let resolution = hir::nameres::resolve_module(&db, module);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    let env = trait_env_for_module(&db, module_id);

    let boxed_word = adt_ty(&db, module, "Box", vec![Ty::word(&db)]);
    let size = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, module, "StorageSize")),
        boxed_word,
        Vec::new(),
    );
    let first_size = solve(&db, env, canonical_goal(&db, size));
    assert!(matches!(
        &first_size,
        Solution::Unique {
            evidence: Evidence::Derived {
                kind: DerivedClauseKind::StorageSize { .. },
                sub_evidence,
                ..
            },
            ..
        } if matches!(sub_evidence.as_slice(), [Evidence::Instance { .. }])
    ));
    assert_eq!(
        solve(&db, env, canonical_goal(&db, size)),
        first_size,
        "revisiting the same ADT must not duplicate derived storage clauses",
    );

    for name in ["CanStore", "CanWrite"] {
        let access = Pred::in_class(
            &db,
            ClassId::User(class_def(&db, module, name)),
            storage_ty(&db, module, boxed_word),
            vec![boxed_word],
        );
        let Solution::Unique {
            evidence: Evidence::Derived {
                kind, sub_evidence, ..
            },
            ..
        } = solve(&db, env, canonical_goal(&db, access))
        else {
            panic!("missing derived {name}")
        };
        assert!(matches!(
            (name, kind),
            ("CanStore", DerivedClauseKind::CanStore { .. })
                | ("CanWrite", DerivedClauseKind::CanWrite { .. })
        ));
        let word = Ty::word(&db);
        let expected = [
            Pred::in_class(
                &db,
                ClassId::User(class_def(&db, module, name)),
                storage_ty(&db, module, word),
                vec![word],
            ),
            Pred::in_class(
                &db,
                ClassId::User(class_def(&db, module, "StorageSize")),
                word,
                vec![],
            ),
        ]
        .map(|pred| match solve(&db, env, canonical_goal(&db, pred)) {
            Solution::Unique { evidence, .. } => evidence,
            other => panic!("missing parameter evidence: {other:?}"),
        });
        assert_eq!(sub_evidence, expected);
    }

    let boxed_bool = adt_ty(&db, module, "Box", vec![Ty::bool(&db)]);
    let unsupported = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, module, "CanStore")),
        storage_ty(&db, module, boxed_bool),
        vec![boxed_bool],
    );
    assert!(matches!(
        solve(&db, env, canonical_goal(&db, unsupported)),
        Solution::NoSolution
    ));
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/derived_storage_solver/forwarding_store", glob: "*.sol")]
fn a_forwarded_store_needs_a_write_method(fixture: dir_test::Fixture<&str>) {
    let mut db = TestDb::default();
    let key = load_main_source(&mut db, fixture.content());
    insert_small_std_generic(&mut db);
    let id = module_id_from_key(&db, &key);
    let module = parse_file_to_hir(&db, db.module_file(id).unwrap()).module(&db);
    let env = trait_env_for_module(&db, id);
    let boxed = adt_ty(&db, module, "Box", vec![]);
    let access = |name| {
        let goal = Pred::in_class(
            &db,
            ClassId::User(class_def(&db, module, name)),
            storage_ty(&db, module, boxed),
            vec![boxed],
        );
        solve(&db, env, canonical_goal(&db, goal))
    };
    assert!(matches!(access("CanWrite"), Solution::Unique { .. }));
    assert_eq!(access("CanStore"), Solution::NoSolution);
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/derived_storage_solver/representation_access", glob: "*.sol")]
fn representation_access_must_follow_from_the_impl_premises(fixture: dir_test::Fixture<&str>) {
    let mut db = TestDb::default();
    let key = load_main_source(&mut db, fixture.content());
    insert_small_std_generic(&mut db);
    let id = module_id_from_key(&db, &key);
    let module = parse_file_to_hir(&db, db.module_file(id).unwrap()).module(&db);
    let env = trait_env_for_module(&db, id);
    // Leaf<word> has both operations. That suffices for Fixed and its
    // earlier-declared wrapper, but does not prove the body of Open<a>.
    for (name, args, read, write) in [
        ("Outer", vec![], true, true),
        ("Fixed", vec![], true, true),
        ("WriteOnly", vec![], false, true),
        ("Ambiguous", vec![], false, false),
        // Manual has the same ambiguous representation. Once its derived
        // impls are absent, its own impls suffice for the wrapper.
        ("ViaManual", vec![], true, true),
        ("Open", vec![Ty::word(&db)], false, false),
        // The handwritten readers make each other's derived alternatives
        // ambiguous. Neither writer has a starting proof.
        ("Left", vec![], true, false),
        ("Right", vec![], true, false),
        // A wrapper outside the cycle can still use Left's written reader.
        ("ViaLeft", vec![], true, false),
        ("Dependent", vec![], true, false),
    ] {
        let ty = adt_ty(&db, module, name, args);
        for (class, available) in [("CanStore", read), ("CanWrite", write)] {
            let goal = Pred::in_class(
                &db,
                ClassId::User(class_def(&db, module, class)),
                storage_ty(&db, module, ty),
                vec![ty],
            );
            let result = solve(&db, env, canonical_goal(&db, goal));
            if available {
                assert!(matches!(result, Solution::Unique { .. }), "{name}: {class}");
            } else {
                assert_eq!(result, Solution::NoSolution, "{name}: {class}");
            }
        }
    }
    // Dependent needs the default for Seeded. Replacing that default
    // with a derived reader would make the two proofs circular.
    let seeded = adt_ty(&db, module, "Seeded", vec![]);
    let read = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, module, "CanStore")),
        storage_ty(&db, module, seeded),
        vec![seeded],
    );
    assert!(matches!(
        solve(&db, env, canonical_goal(&db, read)),
        Solution::Unique {
            evidence: Evidence::Instance { .. },
            ..
        }
    ));
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/derived_storage_solver/recursive_storage_derivation_is_a_per_type_skip", glob: "*.sol")]
fn recursive_storage_derivation_is_a_per_type_skip(fixture: dir_test::Fixture<&str>) {
    let mut db = TestDb::default();
    let key = load_main_source(&mut db, fixture.content());
    insert_small_std_generic(&mut db);
    let module_id = module_id_from_key(&db, &key);
    let file = db.module_file(module_id).expect("main source file");
    let module = parse_file_to_hir(&db, file).module(&db);
    let env = trait_env_for_module(&db, module_id);
    let size = ClassId::User(class_def(&db, module, "StorageSize"));

    for (name, expected) in [("Point", true), ("Recursive", false)] {
        let goal = Pred::in_class(&db, size, adt_ty(&db, module, name, Vec::new()), Vec::new());
        assert_eq!(
            matches!(
                solve(&db, env, canonical_goal(&db, goal)),
                Solution::Unique {
                    evidence: Evidence::Derived {
                        kind: DerivedClauseKind::StorageSize { .. },
                        ..
                    },
                    ..
                }
            ),
            expected,
            "unexpected storage derivation result for {name}",
        );
    }
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/solver/derived_storage_imported", glob: "main.sol")]
fn derives_storage_evidence_for_a_qualified_imported_adt(fixture: dir_test::Fixture<&str>) {
    let fixture = std::path::Path::new(fixture.path()).parent().unwrap();
    let repo_root = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let mut db = TestDb::default();
    let entry = load_fixture_case(&mut db, fixture, &repo_root, BTreeMap::new());
    insert_small_std_generic(&mut db);
    load_reachable_modules(&mut db, entry.clone());

    let main_id = module_id_from_key(&db, &entry);
    let storage_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["storage_support".to_owned()],
        },
    );
    let types_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["types".to_owned()],
        },
    );
    let support =
        parse_file_to_hir(&db, db.module_file(storage_id).expect("storage support")).module(&db);
    let types = parse_file_to_hir(&db, db.module_file(types_id).expect("types source")).module(&db);
    let boxed_word = adt_ty(&db, types, "Box", vec![Ty::word(&db)]);
    let goal = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, support, "CanStore")),
        storage_ty(&db, support, boxed_word),
        vec![boxed_word],
    );
    assert!(matches!(
        solve(
            &db,
            trait_env_for_module(&db, main_id),
            canonical_goal(&db, goal),
        ),
        Solution::Unique {
            evidence: Evidence::Derived {
                kind: DerivedClauseKind::CanStore { .. },
                ..
            },
            ..
        }
    ));
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/solver/derived_storage_reexport_visibility", glob: "main.sol")]
fn reexport_edges_expose_derived_storage_instances(fixture: dir_test::Fixture<&str>) {
    let fixture = std::path::Path::new(fixture.path()).parent().unwrap();
    let repo_root = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let mut db = TestDb::default();
    let entry = load_fixture_case(&mut db, fixture, &repo_root, BTreeMap::new());
    insert_small_std_generic(&mut db);
    load_reachable_modules(&mut db, entry.clone());

    let main_id = module_id_from_key(&db, &entry);
    let storage_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["storage_support".to_owned()],
        },
    );
    let types_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["types".to_owned()],
        },
    );
    let support =
        parse_file_to_hir(&db, db.module_file(storage_id).expect("storage support")).module(&db);
    let types = parse_file_to_hir(&db, db.module_file(types_id).expect("types source")).module(&db);
    let boxed_word = adt_ty(&db, types, "Box", vec![Ty::word(&db)]);
    let goal = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, support, "CanStore")),
        storage_ty(&db, support, boxed_word),
        vec![boxed_word],
    );
    assert!(matches!(
        solve(
            &db,
            trait_env_for_module(&db, main_id),
            canonical_goal(&db, goal),
        ),
        Solution::Unique { .. }
    ));
}

#[dir_test::dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/solver/derived_storage_imported_inactive", glob: "main.sol")]
fn importing_storage_marker_does_not_retroactively_activate_an_adt(
    fixture: dir_test::Fixture<&str>,
) {
    let fixture = std::path::Path::new(fixture.path()).parent().unwrap();
    let repo_root = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let mut db = TestDb::default();
    let entry = load_fixture_case(&mut db, fixture, &repo_root, BTreeMap::new());
    insert_small_std_generic(&mut db);
    load_reachable_modules(&mut db, entry.clone());

    let main_id = module_id_from_key(&db, &entry);
    let storage_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["storage_support".to_owned()],
        },
    );
    let types_id = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["types".to_owned()],
        },
    );
    let support =
        parse_file_to_hir(&db, db.module_file(storage_id).expect("storage support")).module(&db);
    let types = parse_file_to_hir(&db, db.module_file(types_id).expect("types source")).module(&db);
    let boxed_word = adt_ty(&db, types, "Box", vec![Ty::word(&db)]);
    let goal = Pred::in_class(
        &db,
        ClassId::User(class_def(&db, support, "StorageSize")),
        boxed_word,
        Vec::new(),
    );
    assert!(matches!(
        solve(
            &db,
            trait_env_for_module(&db, main_id),
            canonical_goal(&db, goal),
        ),
        Solution::NoSolution
    ));
}
