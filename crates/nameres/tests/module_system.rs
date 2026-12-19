use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use annotate_snippets::Renderer;
use hir::{
    diag::{Diagnostic, sort_dedup_rendered_diagnostics},
    input::SourceFile,
};
use parser::parse_file_to_hir;
use rustc_hash::{FxHashMap, FxHashSet};
use salsa::Setter;
use solcore_nameres::{
    LibraryId, ModuleFileSnapshot, ModuleFsSnapshot, ModuleGraph, ModuleId, ModuleKey, ModuleTree,
    Namespace, auto_import_candidates, auto_import_constructor_candidates, auto_import_index,
    auto_import_module_candidates, module_diagnostics, module_env, module_id_from_key,
    module_imports, module_key_for_path, public_interface, reachable_diagnostics,
    resolve_module_path_candidate, resolve_reachable_full, source_import_path,
    strongly_connected_components,
};
use url::Url;

#[salsa::db]
#[derive(Clone, Default)]
struct TestDb {
    storage: salsa::Storage<Self>,
    module_tree: Option<ModuleTree>,
    module_fs_snapshot: Option<ModuleFsSnapshot>,
    module_file_snapshot: Option<ModuleFileSnapshot>,
    module_files: FxHashMap<ModuleKey, SourceFile>,
}

impl TestDb {
    fn sync_module_files(&mut self) {
        let files = self
            .module_files
            .iter()
            .map(|(key, file)| (key.clone(), *file))
            .collect();
        if let Some(snapshot) = self.module_file_snapshot {
            if snapshot.files(self) != &files {
                snapshot.set_files(self).to(files);
            }
        } else {
            self.module_file_snapshot = Some(ModuleFileSnapshot::new(self, files));
        }
    }

    fn insert_module_file(&mut self, key: ModuleKey, file: SourceFile) {
        if self.module_files.insert(key, file) != Some(file) {
            self.sync_module_files();
        }
    }
}

#[salsa::db]
impl salsa::Database for TestDb {}

#[salsa::db]
impl hir::Db for TestDb {
    fn def_location_table<'db>(
        &'db self,
        file: SourceFile,
    ) -> &'db hir::anchor::DefLocationTable<'db> {
        parse_file_to_hir(self, file).def_locations(self)
    }
}

#[salsa::db]
impl parser::Db for TestDb {}

#[salsa::db]
impl solcore_nameres::Db for TestDb {
    fn module_tree(&self) -> ModuleTree {
        self.module_tree.expect("test module tree initialized")
    }

    fn module_fs_snapshot(&self) -> ModuleFsSnapshot {
        self.module_fs_snapshot
            .expect("test module filesystem snapshot initialized")
    }

    fn module_file_snapshot(&self) -> ModuleFileSnapshot {
        self.module_file_snapshot
            .expect("test module file snapshot initialized")
    }

    fn module_file<'db>(&'db self, module: ModuleId<'db>) -> Option<SourceFile> {
        self.module_file_snapshot()
            .files(self)
            .get(&module.key(self))
            .copied()
    }
}

#[test]
fn module_keys_reject_parent_directory_components() {
    let root = Path::new("workspace");
    let spelled_with_parent = Path::new("workspace/src/../src/main.sol");

    assert!(
        module_key_for_path(LibraryId::Main, root, spelled_with_parent).is_none(),
        "unnormalized parent components must not enter logical module keys"
    );
}

#[test]
fn plain_import_has_no_diagnostics() {
    let fixture = fixture_dir("ok/plain");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (graph, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
    assert_eq!(graph.modules.len(), 2);

    let util = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["util".to_owned()],
        },
    );
    let interface = public_interface(&db, util);
    assert!(interface.terms.contains_key("value"));
}

#[test]
fn auto_imports_index_unreachable_public_symbols_and_rank_direct_exports_first() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; export { wanted }; function wanted() returns (word) { return 0; }",
        ),
        (
            vec!["direct"],
            "pragma solcore; export { wanted, Thing, Eqish }; function wanted() returns (word) { return 1; } enum Thing { Thing } trait Eqish<a> {}",
        ),
        (vec!["wrapper"], "pragma solcore; export direct.{wanted};"),
        (
            vec!["private"],
            "pragma solcore; function wanted() returns (word) { return 2; }",
        ),
        (
            vec!["broken"],
            "pragma solcore; export { wanted }; lost(x) returns (word) { return 0; } function wanted() returns (word) { return 3; }",
        ),
        (
            vec!["broken_wrapper"],
            "pragma solcore; export broken.{wanted};",
        ),
        (
            vec!["ambiguous"],
            "pragma solcore; export direct.{wanted}; export other.{wanted};",
        ),
        (
            vec!["other"],
            "pragma solcore; export { wanted }; function wanted() returns (word) { return 4; }",
        ),
        (
            vec!["term_collision"],
            "pragma solcore; export { Clash }; function Clash() returns (word) { return 5; }",
        ),
        (
            vec!["type_collision"],
            "pragma solcore; export { Clash }; enum Clash { Clash }",
        ),
        (
            vec!["namespace_ambiguous"],
            "pragma solcore; export term_collision.{Clash}; export type_collision.{Clash};",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    let broken_wrapper = module_id_from_key(&db, &module_key(["broken_wrapper"]));
    assert!(
        public_interface(&db, broken_wrapper)
            .terms
            .contains_key("wanted")
    );
    let namespace_ambiguous = module_id_from_key(&db, &module_key(["namespace_ambiguous"]));
    let ambiguous_interface = public_interface(&db, namespace_ambiguous);
    assert!(ambiguous_interface.terms.contains_key("Clash"));
    assert!(ambiguous_interface.types.contains_key("Clash"));

    let candidates = auto_import_candidates(&db, importing, "wanted", Namespace::Term);
    let paths = candidates
        .iter()
        .map(|candidate| candidate.import_path.as_str())
        .collect::<Vec<_>>();
    assert_eq!(paths, ["lib.direct", "lib.other", "lib.wrapper"]);
    assert!(!candidates[0].is_reexport());
    assert!(!candidates[1].is_reexport());
    assert!(candidates[2].is_reexport());
    assert!(
        candidates
            .iter()
            .all(|candidate| candidate.public_name == "wanted")
    );

    let type_candidates = auto_import_candidates(&db, importing, "Thing", Namespace::Type);
    assert_eq!(type_candidates.len(), 1);
    assert_eq!(type_candidates[0].import_path, "lib.direct");
    assert!(auto_import_candidates(&db, importing, "Thing", Namespace::Term).is_empty());
    let class_candidates = auto_import_candidates(&db, importing, "Eqish", Namespace::Class);
    assert_eq!(class_candidates.len(), 1);
    assert_eq!(class_candidates[0].import_path, "lib.direct");
    assert_eq!(
        auto_import_candidates(&db, importing, "Clash", Namespace::Term)[0].import_path,
        "lib.term_collision"
    );
    assert_eq!(
        auto_import_candidates(&db, importing, "Clash", Namespace::Type)[0].import_path,
        "lib.type_collision"
    );

    let index = auto_import_index(&db, importing);
    assert!(
        index
            .iter()
            .all(|candidate| candidate.provider != importing)
    );
    assert!(
        index
            .iter()
            .all(|candidate| candidate.import_path != "lib.private")
    );
    assert!(
        index
            .iter()
            .all(|candidate| candidate.import_path != "lib.broken")
    );
    assert!(
        index
            .iter()
            .all(|candidate| candidate.import_path != "lib.broken_wrapper")
    );
    assert!(
        index
            .iter()
            .all(|candidate| candidate.import_path != "lib.ambiguous")
    );
    assert!(
        index
            .iter()
            .all(|candidate| candidate.import_path != "lib.namespace_ambiguous")
    );
}

#[test]
fn constructor_auto_imports_require_the_requested_constructor_to_be_visible() {
    let (db, entry) = load_sources([
        (vec!["main"], "pragma solcore; function main() {}"),
        (
            vec!["full"],
            "pragma solcore; export { Option(*) }; enum Option { None, Some(word) }",
        ),
        (
            vec!["opaque"],
            "pragma solcore; export { Option }; enum Option { None, Some(word) }",
        ),
        (
            vec!["partial"],
            "pragma solcore; export { Option(Some) }; enum Option { None, Some(word) }",
        ),
        (
            vec!["wrapper"],
            "pragma solcore; export full.{Option(Some)};",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    let some_paths = auto_import_constructor_candidates(&db, importing, "Option", "Some")
        .into_iter()
        .map(|candidate| candidate.import_path)
        .collect::<Vec<_>>();
    assert_eq!(some_paths, ["lib.full", "lib.partial", "lib.wrapper"]);

    let none_paths = auto_import_constructor_candidates(&db, importing, "Option", "None")
        .into_iter()
        .map(|candidate| candidate.import_path)
        .collect::<Vec<_>>();
    assert_eq!(none_paths, ["lib.full"]);
    assert!(auto_import_constructor_candidates(&db, importing, "Option", "Missing").is_empty());
    assert!(auto_import_constructor_candidates(&db, importing, "bad.name", "Some").is_empty());
}

#[test]
fn module_auto_imports_match_the_default_qualifier_and_public_member() {
    let (db, entry) = load_sources([
        (vec!["main"], "pragma solcore; function main() {}"),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
        (
            vec!["two", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
        (
            vec!["aaa", "math"],
            "pragma solcore; export lib.one.math.{value};",
        ),
        (
            vec!["private", "math"],
            "pragma solcore; function value() returns (word) { return 3; }",
        ),
        (
            vec!["broken", "math"],
            "pragma solcore; export { value }; lost(x) returns (word) { return 0; } function value() returns (word) { return 4; }",
        ),
        (
            vec!["other"],
            "pragma solcore; export { value }; function value() returns (word) { return 5; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    let candidates = auto_import_module_candidates(&db, importing, "math", "value");
    let paths = candidates
        .iter()
        .map(|candidate| candidate.import_path.as_str())
        .collect::<Vec<_>>();
    assert_eq!(paths, ["lib.one.math", "lib.two.math", "lib.aaa.math"]);
    assert!(
        candidates
            .iter()
            .all(|candidate| { candidate.qualifier == "math" && candidate.member == "value" })
    );
    assert!(auto_import_module_candidates(&db, importing, "other", "private").is_empty());
    assert!(auto_import_module_candidates(&db, importing, "one.math", "value").is_empty());
}

#[test]
fn module_auto_imports_require_an_immediate_term_member() {
    let (db, entry) = load_sources([
        (vec!["main"], "pragma solcore; function main() {}"),
        (
            vec!["types", "math"],
            "pragma solcore; export { Value }; enum Value { Value(word) }",
        ),
        (
            vec!["aliases", "math"],
            "pragma solcore; export lib.target as nested;",
        ),
        (
            vec!["target"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    assert!(auto_import_module_candidates(&db, importing, "math", "Value").is_empty());
    assert!(auto_import_module_candidates(&db, importing, "math", "nested").is_empty());
}

#[test]
fn module_auto_imports_do_not_create_duplicate_default_qualifiers() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import lib.existing.math; function main() {}",
        ),
        (
            vec!["existing", "math"],
            "pragma solcore; export { old }; function old() returns (word) { return 1; }",
        ),
        (
            vec!["candidate", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import * as math from lib.existing; function main() {}",
        ),
        (
            vec!["existing"],
            "pragma solcore; export { old }; function old() returns (word) { return 1; }",
        ),
        (
            vec!["candidate", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import lib.math.deep; function main() {}",
        ),
        (
            vec!["math", "deep"],
            "pragma solcore; export { old }; function old() returns (word) { return 1; }",
        ),
        (
            vec!["other", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());
}

#[test]
fn module_auto_imports_do_not_conflict_with_unqualified_bindings() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; function math() returns (word) { return 0; } function main() {}",
        ),
        (
            vec!["candidate", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {math} from lib.names; function main() {}",
        ),
        (
            vec!["names"],
            "pragma solcore; export { math }; function math() returns (word) { return 0; }",
        ),
        (
            vec!["candidate", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());
}

#[test]
fn module_qualifier_conflicts_with_selected_term_in_either_import_order() {
    for imports in [
        "pragma solcore; import util; import {util} from other;",
        "pragma solcore; import {util} from other; import util;",
    ] {
        let main = format!("{imports} function main() {{}}");
        let (db, entry) = load_sources([
            (vec!["main"], main.as_str()),
            (
                vec!["util"],
                "pragma solcore; function value() returns (word) { return 0; }",
            ),
            (
                vec!["other"],
                "pragma solcore; export { util }; function util() returns (word) { return 1; }",
            ),
        ]);
        let module = module_id_from_key(&db, &entry);
        assert_eq!(
            module_diagnostic_codes(&db, module),
            ["SC0121"],
            "pragma solcore; import order should not affect qualifier conflicts: {imports}"
        );
    }
}

#[test]
fn functions_data_types_and_traits_conflict_with_the_same_module_qualifiers() {
    for declaration in [
        "function X() {}",
        "enum X { A(word) }",
        "struct X { value: word; }",
        "trait X<a> {}",
    ] {
        for (import, conflict) in [
            ("import X;", true),
            ("import other.X;", true),
            ("import lib.X.inner;", true),
            ("import * as X from other;", true),
            ("import * as X from main.inner;", true),
            ("import * as Y from other.X;", false),
            ("import { f } from other.X;", false),
            ("import * from other.X;", false),
            ("import other.X.inner;", false),
        ] {
            let main = format!("pragma solcore; {import} {declaration}");
            let provider = "pragma solcore; export { f }; function f() {}";
            let (db, entry) = load_sources([
                (vec!["main"], main.as_str()),
                (vec!["X"], provider),
                (vec!["X", "inner"], provider),
                (vec!["main", "inner"], provider),
                (vec!["other"], provider),
                (vec!["other", "X"], provider),
                (vec!["other", "X", "inner"], provider),
            ]);
            let codes = module_diagnostic_codes(&db, module_id_from_key(&db, &entry));
            if conflict {
                assert_eq!(codes, ["SC0121"], "{main}");
            } else {
                assert!(codes.is_empty(), "{main}: {codes:?}");
            }
        }
    }
}

#[test]
fn module_qualifier_conflicts_with_selected_data_type_or_trait_in_either_import_order() {
    for selected in ["import { D as X } from other;", "import * from other;"] {
        for imports in [
            format!("import X; {selected}"),
            format!("{selected} import X;"),
        ] {
            let main = format!("pragma solcore; {imports}");
            let (db, entry) = load_sources([
                (vec!["main"], main.as_str()),
                (vec!["X"], "pragma solcore;"),
                (
                    vec!["other"],
                    "pragma solcore; export { D, X }; enum D { A } trait X<a> {}",
                ),
            ]);
            let module = module_id_from_key(&db, &entry);
            assert_eq!(module_diagnostic_codes(&db, module), ["SC0121"], "{main}");
        }
    }
}

#[test]
fn module_auto_imports_check_every_generated_prefix_binding() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; function one() returns (word) { return 0; } function main() {}",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
        (
            vec!["two", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    let paths = auto_import_module_candidates(&db, importing, "math", "value")
        .into_iter()
        .map(|candidate| candidate.import_path)
        .collect::<Vec<_>>();
    assert_eq!(paths, ["lib.two.math"]);

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; enum one { One } function main() {}",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {one} from lib.names; function main() {}",
        ),
        (
            vec!["names"],
            "pragma solcore; export { one }; function one() returns (word) { return 0; }",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());
}

#[test]
fn module_auto_imports_check_contract_local_prefix_bindings() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore;\ncontract C {\n                one: word;\n                enum two {Two}\n                function three() returns (word) { return 0; }\n                function main() {}\n            }",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
        (
            vec!["two", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 2; }",
        ),
        (
            vec!["three", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 3; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());
}

#[test]
fn module_auto_imports_check_resolved_and_unresolved_plain_import_prefixes() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import lib.one.deep; function main() {}",
        ),
        (
            vec!["one", "deep"],
            "pragma solcore; export { old }; function old() returns (word) { return 0; }",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());

    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import lib.missing.deep; function main() {}",
        ),
        (
            vec!["missing", "math"],
            "pragma solcore; export { value }; function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    assert!(auto_import_module_candidates(&db, importing, "math", "value").is_empty());
}

#[test]
fn module_auto_imports_allow_a_separate_plain_import_after_a_selective_import() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {other} from lib.one.math; function main() {}",
        ),
        (
            vec!["one", "math"],
            "pragma solcore; export { other, value }; function other() returns (word) { return 0; } function value() returns (word) { return 1; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    let candidates = auto_import_module_candidates(&db, importing, "math", "value");
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].import_path, "lib.one.math");
}

#[test]
fn auto_imports_exclude_namespace_blind_selector_collisions_within_one_provider() {
    let (db, entry) = load_sources([
        (vec!["main"], "pragma solcore; function main() {}"),
        (
            vec!["provider"],
            "pragma solcore;\nexport { Shared, term_only, TypeOnly };\n             function Shared() returns (word) { return 1; }\n             enum Shared {Shared}\n             function term_only() returns (word) { return 2; }\n             enum TypeOnly {TypeOnly}",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);
    let provider = module_id_from_key(&db, &module_key(["provider"]));
    let interface = public_interface(&db, provider);
    assert!(interface.terms.contains_key("Shared"));
    assert!(interface.types.contains_key("Shared"));

    assert!(auto_import_candidates(&db, importing, "Shared", Namespace::Term).is_empty());
    assert!(auto_import_candidates(&db, importing, "Shared", Namespace::Type).is_empty());

    let term_candidates = auto_import_candidates(&db, importing, "term_only", Namespace::Term);
    assert_eq!(term_candidates.len(), 1);
    assert_eq!(term_candidates[0].import_path, "lib.provider");
    let type_candidates = auto_import_candidates(&db, importing, "TypeOnly", Namespace::Type);
    assert_eq!(type_candidates.len(), 1);
    assert_eq!(type_candidates[0].import_path, "lib.provider");
}

#[test]
fn auto_imports_suppress_different_target_for_explicit_selector_but_keep_same_target() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {Foo} from lib.a; function main() {}",
        ),
        (
            vec!["a"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 1; }",
        ),
        (
            vec!["b"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    let candidates = auto_import_candidates(&db, importing, "Foo", Namespace::Term);
    let paths = candidates
        .iter()
        .map(|candidate| candidate.import_path.as_str())
        .collect::<Vec<_>>();
    assert_eq!(paths, ["lib.a"]);
}

#[test]
fn auto_imports_consider_selector_aliases_by_their_local_name() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {Original as Foo} from lib.a; function main() {}",
        ),
        (
            vec!["a"],
            "pragma solcore; export { Original }; function Original() returns (word) { return 1; }",
        ),
        (
            vec!["b"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    assert!(auto_import_candidates(&db, importing, "Foo", Namespace::Term).is_empty());
}

#[test]
fn auto_imports_consider_bindings_from_wildcard_selectors() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import * from lib.a; function main() {}",
        ),
        (
            vec!["a"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 1; }",
        ),
        (
            vec!["b"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 2; }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    let candidates = auto_import_candidates(&db, importing, "Foo", Namespace::Term);
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].import_path, "lib.a");
}

#[test]
fn auto_imports_suppress_cross_namespace_collisions_from_different_targets() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import {Foo} from lib.a; function main() {}",
        ),
        (
            vec!["a"],
            "pragma solcore; export { Foo }; function Foo() returns (word) { return 1; }",
        ),
        (
            vec!["b"],
            "pragma solcore; export { Foo }; enum Foo { Foo }",
        ),
    ]);
    let importing = module_id_from_key(&db, &entry);

    assert!(auto_import_candidates(&db, importing, "Foo", Namespace::Type).is_empty());
}

#[test]
fn auto_imports_keep_main_workspace_namespaces_isolated() {
    let workspace_a = "1111111111111111";
    let workspace_b = "2222222222222222";
    let detached = "3333333333333333";
    let (db, entry) = load_sources([
        (
            vec!["__solcore_workspace__", workspace_a, "main"],
            "pragma solcore; function main() {}",
        ),
        (
            vec!["__solcore_workspace__", workspace_a, "nested", "util"],
            "pragma solcore; export { wanted }; function wanted() returns (word) { return 1; }",
        ),
        (
            vec!["__solcore_workspace__", workspace_b, "nested", "util"],
            "pragma solcore; export { wanted }; function wanted() returns (word) { return 2; }",
        ),
        (
            vec!["__solcore_detached__", detached, "main"],
            "pragma solcore; function main() {}",
        ),
        (
            vec!["__solcore_detached__", detached, "nested", "util"],
            "pragma solcore; export { wanted }; function wanted() returns (word) { return 3; }",
        ),
    ]);
    let importing = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec![
                "__solcore_workspace__".to_owned(),
                workspace_a.to_owned(),
                "main".to_owned(),
            ],
        },
    );
    // `load_sources` always reports `main` as its convenience entry; make sure
    // this test does not accidentally exercise that unrelated synthetic key.
    assert_ne!(importing, module_id_from_key(&db, &entry));

    let candidates = auto_import_candidates(&db, importing, "wanted", Namespace::Term);
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].import_path, "lib.nested.util");
    assert_eq!(
        candidates[0].provider.logical_path(&db),
        &[
            "__solcore_workspace__".to_owned(),
            workspace_a.to_owned(),
            "nested".to_owned(),
            "util".to_owned(),
        ]
    );
    assert!(!candidates[0].import_path.contains("__solcore_workspace__"));

    let module_candidates = auto_import_module_candidates(&db, importing, "util", "wanted");
    assert_eq!(module_candidates.len(), 1);
    assert_eq!(module_candidates[0].import_path, "lib.nested.util");
    assert_eq!(module_candidates[0].provider, candidates[0].provider);

    let detached_importing = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec![
                "__solcore_detached__".to_owned(),
                detached.to_owned(),
                "main".to_owned(),
            ],
        },
    );
    let detached_candidates =
        auto_import_candidates(&db, detached_importing, "wanted", Namespace::Term);
    assert_eq!(detached_candidates.len(), 1);
    assert_eq!(detached_candidates[0].import_path, "lib.nested.util");
    assert_eq!(
        &detached_candidates[0].provider.logical_path(&db)[..2],
        &["__solcore_detached__".to_owned(), detached.to_owned()]
    );
}

#[test]
fn source_import_paths_use_canonical_library_syntax() {
    let mut db = TestDb::default();
    let external_roots = BTreeMap::from([
        ("pkg".to_owned(), PathBuf::from("/memory/pkg")),
        ("bad-name".to_owned(), PathBuf::from("/memory/bad-name")),
    ]);
    db.module_tree = Some(ModuleTree::new(
        &db,
        PathBuf::from("/memory/main"),
        PathBuf::from("/memory/std"),
        external_roots,
    ));
    db.module_fs_snapshot = Some(ModuleFsSnapshot::new(&db, BTreeSet::new(), BTreeMap::new()));
    let keys = [
        ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["main".to_owned()],
        },
        ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["nested".to_owned(), "util".to_owned()],
        },
        ModuleKey {
            library: LibraryId::Std,
            logical_path: vec!["collections".to_owned(), "list".to_owned()],
        },
        ModuleKey {
            library: LibraryId::External("pkg".to_owned()),
            logical_path: vec!["math".to_owned(), "api".to_owned()],
        },
    ];
    let sources = [
        "pragma solcore; function main() {}",
        "pragma solcore; function local_only() {}",
        "pragma solcore; export { std_value }; function std_value() returns (word) { return 1; }",
        "pragma solcore; export { external_value }; function external_value() returns (word) { return 2; }",
    ];
    for (key, source) in keys.iter().zip(sources) {
        let file = SourceFile::new(&db, fixture_url(key), Some(source.to_owned()));
        db.insert_module_file(key.clone(), file);
    }
    let modules = keys
        .iter()
        .map(|key| module_id_from_key(&db, key))
        .collect::<Vec<_>>();

    assert_eq!(source_import_path(&db, modules[0], modules[0]), None);
    assert_eq!(
        source_import_path(&db, modules[0], modules[1]).as_deref(),
        Some("lib.nested.util")
    );
    assert_eq!(
        source_import_path(&db, modules[0], modules[2]).as_deref(),
        Some("std.collections.list")
    );
    assert_eq!(
        source_import_path(&db, modules[0], modules[3]).as_deref(),
        Some("@pkg.math.api")
    );
    for (index, (path, expected)) in [
        ("lib.nested.util", modules[1]),
        ("std.collections.list", modules[2]),
        ("@pkg.math.api", modules[3]),
    ]
    .into_iter()
    .enumerate()
    {
        let file = SourceFile::new(
            &db,
            format!("memory:///roundtrip-{index}.sol")
                .parse()
                .expect("round-trip test URL"),
            Some(format!("pragma solcore; import {path};")),
        );
        let import_ref = module_imports(&db, file)
            .import_refs
            .into_iter()
            .next()
            .expect("generated path parses as an import");
        assert_eq!(
            resolve_module_path_candidate(&db, modules[0], &import_ref)
                .expect("generated path resolves")
                .module,
            expected
        );
    }

    let invalid_main = ModuleId::new(&db, LibraryId::Main, vec!["bad.path".to_owned()]);
    let invalid_std = ModuleId::new(&db, LibraryId::Std, vec!["bad-name".to_owned()]);
    let invalid_external = ModuleId::new(
        &db,
        LibraryId::External("bad-name".to_owned()),
        vec!["api".to_owned()],
    );
    assert_eq!(source_import_path(&db, modules[0], invalid_main), None);
    assert_eq!(source_import_path(&db, modules[0], invalid_std), None);
    assert_eq!(source_import_path(&db, modules[0], invalid_external), None);
    assert_eq!(
        auto_import_candidates(&db, modules[0], "std_value", Namespace::Term)[0].import_path,
        "std.collections.list"
    );
    assert_eq!(
        auto_import_candidates(&db, modules[0], "external_value", Namespace::Term)[0].import_path,
        "@pkg.math.api"
    );
    assert_eq!(
        auto_import_module_candidates(&db, modules[0], "list", "std_value")[0].import_path,
        "std.collections.list"
    );
    assert_eq!(
        auto_import_module_candidates(&db, modules[0], "api", "external_value")[0].import_path,
        "@pkg.math.api"
    );
}

#[test]
fn std_subpath_falls_back_to_local_module_when_std_module_is_missing() {
    let fixture = fixture_dir("ok/local_std_subpath");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (graph, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);

    let local = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["std".to_owned(), "a".to_owned(), "b".to_owned()],
        },
    );
    assert!(graph.modules.contains(&local));
    let interface = public_interface(&db, local);
    assert!(interface.terms.contains_key("value"));
}

#[test]
fn import_and_export_module_aliases_are_public_bindings() {
    let fixture = fixture_dir("ok/alias");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);

    let main = module_id_from_key(&db, &entry);
    let interface = public_interface(&db, main);
    let target = interface
        .module_aliases
        .get("PublicUtil")
        .expect("exported module alias");
    assert_eq!(target.display(&db), "util");
}

#[test]
fn reexport_chain_exposes_remote_origin() {
    let fixture = fixture_dir("ok/reexport_chain");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);

    let b = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["b".to_owned()],
        },
    );
    let interface = public_interface(&db, b);
    let origin = interface.terms.get("value").expect("re-exported value");
    assert_eq!(origin.module.display(&db), "a");
}

#[test]
fn glob_hiding_uses_the_renamed_reexport_name() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore;\nimport * from lib.wrapper hiding {renamed};\nfunction renamed() returns (word) { return 1; }",
        ),
        (
            vec!["base"],
            "pragma solcore;\nexport { original };\nfunction original() returns (word) { return 0; }",
        ),
        (
            vec!["wrapper"],
            "pragma solcore;\nimport {original as renamed} from lib.base;\nexport { renamed };",
        ),
    ]);

    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
}

#[test]
fn recursive_export_cycle_reaches_fixed_point() {
    let fixture = fixture_dir("ok/cycle");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (graph, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
    assert!(
        strongly_connected_components(&graph)
            .iter()
            .any(|component| component.len() == 2),
        "expected a two-module SCC over export references"
    );

    let a = module_id_from_key(
        &db,
        &ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["a".to_owned()],
        },
    );
    let interface = public_interface(&db, a);
    assert!(interface.terms.contains_key("fa"));
    assert!(interface.terms.contains_key("fb"));
}

#[test]
fn distinct_wildcards_and_wildcards_in_separate_exports_are_accepted() {
    let m = "pragma solcore; export { f, g }; function f() returns (word) { return 1; } function g() returns (word) { return 2; }";
    let n = "pragma solcore; export { k }; function k() returns (word) { return 3; }";
    for exports in [
        "export { *, h };",
        "export { m.*, h };",
        "export m.{ *, f };",
        "export { m.*, n.* };",
        "export { * }; export { * };",
        "export { m.* }; export { m.* };",
        "export m.{ * }; export m.{ * };",
        "export { h }; export { h };",
    ] {
        let main = format!(
            "pragma solcore; import lib.m; import lib.n; {exports} function h() returns (word) {{ return 0; }} function main() {{}}"
        );
        let (db, entry) = load_sources([
            (vec!["main"], main.as_str()),
            (vec!["m"], m),
            (vec!["n"], n),
        ]);
        let (_, diagnostics) = run(&db, &entry);
        assert!(
            diagnostics.is_empty(),
            "expected `{exports}` to be accepted\n{}",
            render_diagnostics(&db, &diagnostics)
        );
    }
}

#[test]
fn the_same_wildcard_twice_in_one_export_list_is_refused() {
    let m = "pragma solcore; export { f }; function f() returns (word) { return 1; }";
    for (exports, name) in [
        ("export { *, * };", "*"),
        ("export { m.*, m.* };", "m.*"),
        ("export m.{ *, * };", "*"),
    ] {
        let main = format!(
            "pragma solcore; import lib.m; {exports} function h() returns (word) {{ return 0; }} function main() {{}}"
        );
        let (db, entry) = load_sources([(vec!["main"], main.as_str()), (vec!["m"], m)]);
        let (_, diagnostics) = run(&db, &entry);
        assert_eq!(diagnostic_codes(&diagnostics), ["SC0124"], "`{exports}`");
        assert_eq!(
            diagnostics[0].message,
            format!("duplicate name `{name}` in export list"),
            "`{exports}`"
        );
    }
}

#[test]
fn external_library_import_uses_configured_root() {
    let fixture = fixture_dir("ok/external");
    let mut external_roots = BTreeMap::new();
    external_roots.insert("pkg".to_owned(), fixture.join("extroot"));
    let (db, entry) = load_fixture(&fixture, external_roots);
    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
}

#[test]
fn wildcard_hiding_validates_against_source_interface() {
    let fixture = fixture_dir("ok/selective_hiding");
    let (db, entry) = load_fixture(&fixture, BTreeMap::new());
    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
}

#[test]
fn selective_alias_hiding_uses_the_source_name() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore;\nimport {original as renamed} from lib hiding {original};\n\
             function renamed() returns (word) { return 1; }\n\
             function main() returns (word) { return renamed(); }",
        ),
        (
            vec!["lib"],
            "pragma solcore; export {original}; function original() returns (word) { return 0; }",
        ),
    ]);

    let (_, diagnostics) = run(&db, &entry);
    assert_no_diagnostics(&db, &diagnostics);
}

#[test]
fn parse_broken_selected_import_does_not_blame_importer() {
    let (db, entry) = load_sources(parse_broken_provider_sources(
        "pragma solcore;\nimport {lost} from util;\n         function main() returns (word) { return lost(0); }",
    ));
    let main = module_id_from_key(&db, &entry);
    assert_eq!(module_diagnostic_codes(&db, main), Vec::<String>::new());

    let util = module_id_from_key(&db, &module_key(["util"]));
    let util_diagnostics = lowered_module_diagnostics(&db, util);
    assert!(!util_diagnostics.is_empty());
    assert_eq!(
        diagnostic_codes(&util_diagnostics),
        vec!["SC0001".to_owned()]
    );
}

#[test]
fn parse_broken_qualified_import_does_not_blame_importer() {
    let (db, entry) = load_sources(parse_broken_provider_sources(
        "pragma solcore;\nimport util;\n         function main() returns (word) { return util.lost(0); }",
    ));
    let main = module_id_from_key(&db, &entry);
    assert_eq!(module_diagnostic_codes(&db, main), Vec::<String>::new());
}

#[test]
fn parse_broken_wildcard_import_suppresses_hidden_constructor() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore;\nimport {Token} from lib;\nimport * from util;\n\
             function main() returns (Token) { return Token.Err(0); }",
        ),
        (
            vec!["lib"],
            "pragma solcore; export {Token(Ok)}; enum Token { Ok(word), Err(word) }",
        ),
        (
            vec!["util"],
            "pragma solcore;\nlost(x) returns (word) { return 0; }\n             function other() {}",
        ),
    ]);
    let main = module_id_from_key(&db, &entry);
    assert_eq!(module_diagnostic_codes(&db, main), Vec::<String>::new());
}

#[test]
fn hidden_constructor_without_broken_imports_is_reported() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore;\nimport {Token} from lib;\n\
             function main() returns (Token) { return Token.Err(0); }",
        ),
        (
            vec!["lib"],
            "pragma solcore; export {Token(Ok)}; enum Token { Ok(word), Err(word) }",
        ),
    ]);
    let main = module_id_from_key(&db, &entry);
    assert_eq!(
        module_diagnostic_codes(&db, main),
        vec!["SC0122".to_owned()]
    );
}

#[test]
fn parse_broken_leaf_does_not_mark_unrelated_module_prefixes_incomplete() {
    let (db, entry) = load_sources([
        (
            vec!["main"],
            "pragma solcore; import lib.a.b.c; import lib.a.x; function main() returns (word) { return a.missing(); }",
        ),
        (
            vec!["a", "b", "c"],
            "pragma solcore; function value() returns (word) { let broken = ; return 1; }",
        ),
        (
            vec!["a", "x"],
            "pragma solcore; function other() returns (word) { return 2; }",
        ),
    ]);
    let main = module_id_from_key(&db, &entry);
    let leaf = module_id_from_key(&db, &module_key(["a", "b", "c"]));
    let sibling = module_id_from_key(&db, &module_key(["a", "x"]));
    let env = module_env(&db, main);

    assert_eq!(env.surface.modules.get("c"), Some(&leaf));
    assert_eq!(env.surface.modules.get("a.b.c"), Some(&leaf));
    assert!(!env.surface.modules.contains_key("a"));
    assert!(!env.surface.modules.contains_key("a.b"));
    assert!(env.surface.module_qualifiers.contains("a"));
    assert!(env.surface.module_qualifiers.contains("a.b"));
    assert_eq!(env.surface.modules.get("a.x"), Some(&sibling));
    assert_eq!(env.surface.module_origins.get("a"), Some(&None));
    assert_eq!(env.surface.module_origins.get("a.b"), Some(&Some(leaf)));
    assert!(env.surface.incomplete_modules.contains("c"));
    assert!(env.surface.incomplete_modules.contains("a.b.c"));
    assert!(!env.surface.incomplete_modules.contains("a"));
    assert!(!env.surface.incomplete_modules.contains("a.b"));
    assert!(
        module_diagnostic_codes(&db, main)
            .iter()
            .any(|code| code == "SC0101"),
        "undefined prefix member should not be suppressed"
    );
}

#[test]
fn parse_broken_module_diagnostics_publish_only_parse_errors() {
    let (db, entry) = load_sources([(
        vec!["main"],
        "pragma solcore;\nfunction main() returns (word) {\n           let x = ;\n           return missing;\n         }",
    )]);
    let main = module_id_from_key(&db, &entry);
    let diagnostics = lowered_module_diagnostics(&db, main);
    assert!(!diagnostics.is_empty());
    assert_eq!(diagnostic_codes(&diagnostics), vec!["SC0001".to_owned()]);
}

#[test]
fn imports_corpus_matches_expectations() {
    std::thread::Builder::new()
        .name("imports-corpus-validation".to_owned())
        .stack_size(64 * 1024 * 1024)
        .spawn(imports_corpus_matches_expectations_impl)
        .expect("spawn corpus validation")
        .join()
        .expect("corpus validation thread");
}

fn imports_corpus_matches_expectations_impl() {
    let root = parser_corpus_imports_dir();
    let mut external_roots = BTreeMap::new();
    external_roots.insert("extlib".to_owned(), root.join("extlib"));

    let mut expected_pass_total = 0usize;
    let mut expected_pass_passing = 0usize;
    let mut expected_fail_total = 0usize;
    let mut expected_fail_failing = 0usize;
    let mut mismatches = Vec::new();

    for case in IMPORT_CORPUS_CASES {
        let path = root.join(case.path);
        if !path.exists() {
            continue;
        }
        let (db, entry) = load_entry(&root, &path, external_roots.clone());
        let (_, diagnostics) = run(&db, &entry);
        let actual_failed = !diagnostics.is_empty();
        let expected_failed = case.expected_failure;

        if expected_failed {
            expected_fail_total += 1;
            expected_fail_failing += usize::from(actual_failed);
        } else {
            expected_pass_total += 1;
            expected_pass_passing += usize::from(!actual_failed);
        }

        if actual_failed != expected_failed {
            mismatches.push(format!(
                "{} expected {} but got {} diagnostics: {:?}",
                case.path,
                if expected_failed {
                    "failure"
                } else {
                    "success"
                },
                diagnostics.len(),
                diagnostics
                    .iter()
                    .filter_map(|diagnostic| diagnostic.code.as_deref())
                    .collect::<Vec<_>>()
            ));
        }
    }

    println!(
        "imports corpus scoreboard: {expected_pass_passing}/{expected_pass_total} expected-pass passing; {expected_fail_failing}/{expected_fail_total} expected-fail failing"
    );

    assert!(
        mismatches.is_empty(),
        "imports corpus verdict mismatches:\n{}",
        mismatches.join("\n")
    );
}

fn run<'db>(db: &'db TestDb, entry: &ModuleKey) -> (ModuleGraph<'db>, Vec<Diagnostic>) {
    let entry = module_id_from_key(db, entry);
    let graph = resolve_reachable_full(db, entry);
    let mut diagnostics = reachable_diagnostics(db, entry)
        .iter()
        .map(|diagnostic| diagnostic.lower(db))
        .collect::<Vec<_>>();
    sort_dedup_diagnostics(db, &mut diagnostics);
    (graph, diagnostics)
}

fn load_fixture(root: &Path, external_roots: BTreeMap<String, PathBuf>) -> (TestDb, ModuleKey) {
    let mut db = TestDb::default();
    let std_root = repo_std_dir();
    db.module_tree = Some(ModuleTree::new(
        &db,
        root.to_path_buf(),
        std_root.clone(),
        external_roots.clone(),
    ));
    db.module_fs_snapshot = Some(module_fs_snapshot_for_roots(
        &db,
        std::iter::once(root)
            .chain(std::iter::once(std_root.as_path()))
            .chain(external_roots.values().map(|path| path.as_path())),
    ));
    load_library_files(&mut db, LibraryId::Main, root, root);
    for (name, external_root) in external_roots {
        load_library_files(
            &mut db,
            LibraryId::External(name),
            &external_root,
            &external_root,
        );
    }

    let entry_path = root.join("main.sol");
    let entry_key = module_key_for_path(LibraryId::Main, root, &entry_path).expect("entry key");
    (db, entry_key)
}

fn load_sources<const N: usize>(sources: [(Vec<&str>, &str); N]) -> (TestDb, ModuleKey) {
    let mut db = TestDb::default();
    let std_root = repo_std_dir();
    db.module_tree = Some(ModuleTree::new(
        &db,
        PathBuf::from("/memory/main"),
        std_root.clone(),
        BTreeMap::new(),
    ));
    db.module_fs_snapshot = Some(module_fs_snapshot_for_roots(
        &db,
        std::iter::once(std_root.as_path()),
    ));
    for (path, source) in sources {
        let key = ModuleKey {
            library: LibraryId::Main,
            logical_path: path.into_iter().map(str::to_owned).collect(),
        };
        let url = fixture_url(&key);
        let file = SourceFile::new(&db, url, Some(source.to_owned()));
        db.insert_module_file(key, file);
    }
    (
        db,
        ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["main".to_owned()],
        },
    )
}

fn parse_broken_provider_sources(main: &str) -> [(Vec<&str>, &str); 2] {
    [
        (vec!["main"], main),
        (
            vec!["util"],
            "pragma solcore;\nlost(x) returns (word) { return 0; }\n             function other() {}",
        ),
    ]
}

fn module_key<const N: usize>(path: [&str; N]) -> ModuleKey {
    ModuleKey {
        library: LibraryId::Main,
        logical_path: path.into_iter().map(str::to_owned).collect(),
    }
}

fn lowered_module_diagnostics<'db>(db: &'db TestDb, module: ModuleId<'db>) -> Vec<Diagnostic> {
    module_diagnostics(db, module)
        .iter()
        .map(|diagnostic| diagnostic.lower(db))
        .collect()
}

fn module_diagnostic_codes(db: &TestDb, module: ModuleId<'_>) -> Vec<String> {
    diagnostic_codes(&lowered_module_diagnostics(db, module))
}

fn diagnostic_codes(diagnostics: &[Diagnostic]) -> Vec<String> {
    diagnostics
        .iter()
        .filter_map(|diagnostic| diagnostic.code.clone())
        .collect()
}

fn load_entry(
    root: &Path,
    entry_path: &Path,
    external_roots: BTreeMap<String, PathBuf>,
) -> (TestDb, ModuleKey) {
    let mut db = TestDb::default();
    let std_root = repo_std_dir();
    db.module_tree = Some(ModuleTree::new(
        &db,
        root.to_path_buf(),
        std_root.clone(),
        external_roots.clone(),
    ));
    db.module_fs_snapshot = Some(module_fs_snapshot_for_roots(
        &db,
        std::iter::once(root)
            .chain(std::iter::once(std_root.as_path()))
            .chain(external_roots.values().map(|path| path.as_path())),
    ));
    let entry_key = module_key_for_path(LibraryId::Main, root, entry_path).expect("entry key");
    let entry_file = source_file_for_path(&db, entry_path);
    db.insert_module_file(entry_key.clone(), entry_file);
    load_reachable_modules(&mut db, entry_key.clone());
    (db, entry_key)
}

fn load_reachable_modules(db: &mut TestDb, entry: ModuleKey) {
    let mut queue = vec![entry];
    let mut visited = FxHashSet::default();

    while let Some(key) = queue.pop() {
        if !visited.insert(key.clone()) {
            continue;
        }
        let Some(file) = db.module_files.get(&key).copied() else {
            continue;
        };
        let targets = {
            let module = module_id_from_key(&*db, &key);
            let refs = solcore_nameres::module_imports(&*db, file);
            refs.import_refs
                .into_iter()
                .chain(refs.export_refs)
                .filter_map(|path| {
                    let resolved = resolve_module_path_candidate(&*db, module, &path).ok()?;
                    Some((resolved.module.key(&*db), resolved.file_path))
                })
                .collect::<Vec<_>>()
        };

        for (target_key, file_path) in targets {
            if !db.module_files.contains_key(&target_key) && file_path.exists() {
                let file = source_file_for_path(db, &file_path);
                db.insert_module_file(target_key.clone(), file);
            }
            if db.module_files.contains_key(&target_key) {
                queue.push(target_key);
            }
        }
    }
}

fn source_file_for_path(db: &TestDb, path: &Path) -> SourceFile {
    let source = fs::read_to_string(path).expect("source file");
    let url = Url::from_file_path(path).expect("file URL");
    SourceFile::new(db, url, Some(source))
}

fn module_fs_snapshot_for_roots<'a>(
    db: &TestDb,
    roots: impl IntoIterator<Item = &'a Path>,
) -> ModuleFsSnapshot {
    let mut existing_files = BTreeSet::new();
    let mut sibling_stems = BTreeMap::<PathBuf, BTreeSet<String>>::new();
    for root in roots {
        collect_module_fs_snapshot(root, &mut existing_files, &mut sibling_stems);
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
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|extension| extension.to_str()) == Some("sol") {
            if path.is_file() {
                existing_files.insert(path.clone());
            }
            if let Some(stem) = path.file_stem().and_then(|stem| stem.to_str()) {
                sibling_stems
                    .entry(dir.to_path_buf())
                    .or_default()
                    .insert(stem.to_owned());
            }
        }
        if path.is_dir() {
            collect_module_fs_snapshot(&path, existing_files, sibling_stems);
        }
    }
}

fn load_library_files(db: &mut TestDb, library: LibraryId, root: &Path, dir: &Path) {
    for entry in fs::read_dir(dir).expect("read fixture directory") {
        let path = entry.expect("fixture entry").path();
        if path.is_dir() {
            load_library_files(db, library.clone(), root, &path);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("sol") {
            let key = module_key_for_path(library.clone(), root, &path).expect("module key");
            let source = fs::read_to_string(&path).expect("fixture source");
            let url = fixture_url(&key);
            let file = SourceFile::new(db, url, Some(source));
            db.insert_module_file(key, file);
        }
    }
}

fn fixture_url(key: &ModuleKey) -> Url {
    let library = match &key.library {
        LibraryId::Main => "main".to_owned(),
        LibraryId::Std => "std".to_owned(),
        LibraryId::External(name) => format!("external/{name}"),
    };
    let path = key.logical_path.join("/");
    format!("memory:///{library}/{path}.sol")
        .parse()
        .expect("fixture memory URL")
}

fn assert_no_diagnostics(db: &TestDb, diagnostics: &[Diagnostic]) {
    assert!(
        diagnostics.is_empty(),
        "expected no diagnostics\n{}",
        render_diagnostics(db, diagnostics)
    );
}

fn render_diagnostics(db: &dyn hir::Db, diagnostics: &[Diagnostic]) -> String {
    if diagnostics.is_empty() {
        return "no diagnostics\n".to_owned();
    }

    let renderer = Renderer::plain();
    let mut output = String::new();
    for (idx, diagnostic) in diagnostics.iter().enumerate() {
        if idx > 0 {
            output.push_str("\n---\n\n");
        }
        output.push_str(&diagnostic.render_with(db, &renderer));
    }
    output
}

fn sort_dedup_diagnostics(db: &dyn hir::Db, diagnostics: &mut Vec<Diagnostic>) {
    sort_dedup_rendered_diagnostics(db, diagnostics);
}

fn fixture_dir(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join(relative)
}

fn parser_corpus_imports_dir() -> PathBuf {
    repo_root()
        .join("crates")
        .join("parser")
        .join("tests")
        .join("fixtures")
        .join("corpus")
        .join("ok")
        .join("test")
        .join("imports")
}

fn repo_std_dir() -> PathBuf {
    repo_root().join("std")
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("nameres crate lives under <repo>/crates/nameres")
        .to_path_buf()
}

#[derive(Clone, Copy)]
struct ImportCorpusCase {
    path: &'static str,
    /// Whether name resolution alone reports diagnostics for this entry.
    expected_failure: bool,
}

const IMPORT_CORPUS_CASES: &[ImportCorpusCase] = &[
    ImportCorpusCase {
        path: "booldef.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolmain.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "unordered_imports_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolalias.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "alias_hides_original_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "boolalias_open_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "boolqualified.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolqualifiedtype.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolaliastype.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "module_unqualified_fun_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "alias_unqualified_fun_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "module_unqualified_type_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "alias_unqualified_type_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "module_unqualified_constr_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "alias_unqualified_constr_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "selective_unqualified_fun_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "transitive_dep_main_module.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "transitive_dep_main_select.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "opaque_alias_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "opaque_select_alias_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "opaque_alias_leak_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "opaque_alias_qualifier_leak_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "opaque_select_direct_leak_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "module_name_shadow.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "wrapper_shadow_success.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "ns_cross_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "ns_constr_dup.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "strict_open_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "boolselect.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolconselect_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "boolconselect_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "nested_alias.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "nested_select.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "nested_foo_and_bar.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "nested_direct_qualifier.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "nested_deep_qualifier.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_import_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_import_mixed.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_import_hiding.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_hiding_amb_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_import_dup.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_export_mixed.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "glob_amb_main_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "glob_import_hiding_unknown_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "select_hiding_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "select_hiding_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "export_item_dup_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "export_module_dup_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "select_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "select_shadow_local.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "select_shadow_param_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "select_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "select_unknown.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "select_dup_item.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "alias_dup.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "amb_main.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "amb_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "dupqual_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "dupqual_module_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "private_helper_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "module_qualified_constructor.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "module_qualified_constructor_pattern.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "module_qualified_constructor_alias.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "type_collision_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "dot_context_expr.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_items_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_select_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_select_alias_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_module_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_module_alias_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_ctor_pattern.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_ctor_expr_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "reexport_ctor_expr_hidden_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "reexport_ctor_hidden_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "hidden_ctor_expr_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "hidden_ctor_dot_fail.sol",
        expected_failure: true,
    },
    ImportCorpusCase {
        path: "hidden_ctor_pattern_fail.sol",
        expected_failure: true,
    },
    // Name resolution accepts this file; type checking rejects it (SC0223).
    ImportCorpusCase {
        path: "hidden_ctor_nonexhaustive_fail.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "hidden_ctor_wildcard_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "rootcheck/nested/main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "rootcheck/nested/relative_and_lib_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "external_lib_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "external_lib_alias_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "import_std_minimal.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "select_alias_item_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "select_alias_multi_ok.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "external_lib_missing_fail.sol",
        expected_failure: true,
    },
    // Name resolution accepts this file; type checking rejects it (SC0201).
    ImportCorpusCase {
        path: "symlink_identity_fail.sol",
        expected_failure: false,
    },
    // Name resolution accepts this file; type checking rejects it (SC0201).
    ImportCorpusCase {
        path: "private_bad_main.sol",
        expected_failure: false,
    },
    // Name resolution accepts this file; type checking rejects it (SC0212).
    ImportCorpusCase {
        path: "pragma_scope_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "selfcycle.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "cycle_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "wild_main.sol",
        expected_failure: false,
    },
    ImportCorpusCase {
        path: "leak_main.sol",
        expected_failure: true,
    },
];
