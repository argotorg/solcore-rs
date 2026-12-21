//! The SAIL document (draft): the typed program before specialization, written
//! as data for a proof environment to load.
//!
//! One document covers all of std. The other libraries contain the modules
//! reachable from the entry module.
//! Nothing here specializes: the writer reads the index, the inference
//! results and the evidence the specializer starts from, and writes every
//! function generically. A function whose body has a form the writer does not
//! write yet keeps its signature and says which form it was (`refused`).
//!
//! # The object sidecar
//!
//! A document's functions have no bytecode. For a run whose frame holds a
//! linked artifact, the driver's `--emit-sail-objects` writes `sail-objects.json`
//! beside the documents (format `solcore.sail-objects/1`; the documents and their
//! hashes are the same with or without it). Each entry of its `contracts` names
//! the document (`library`, `hash`) and the contract row (`contract`, `deploy`,
//! `runtime`, as the row spells them) and has two `sections`, `creation` and
//! `runtime`, one for each phase of the object view a frame runs.
//!
//! A section has the `backend` that made it (`yul`, assembled by `solc` at its
//! `revision`, with the `settings` given to it); its `path` in the object tree;
//! its exact `bytes` in hexadecimal, without constructor arguments, which follow
//! the creation section only when it runs; the `extents` that its `datasize` and
//! `dataoffset` literals resolve to, each with the object name the literals spell,
//! its `kind` (`self`, at offset zero over the whole section, or a direct child
//! `object`), `offset` and `size`; and its raw `data` items (`name`, `offset`,
//! `bytes`). The Yul backend embeds exactly one child, the runtime object, in a
//! creation section and none in a runtime section, and writes no data items, so
//! no two extents share bytes. These fill the object view's `image` (`path`,
//! `bytes`, `embeds` from the child extents) and `data`.
//!
//! A creation section names the child `template` that `setimmutable` patches and
//! its `patches`; a runtime section has the `immutables` that `loadimmutable`
//! reads. Each is a list of keys with their `sites`, the first byte of each
//! 32-byte slot in the order solc reports them, relative to the template's or
//! the section's first byte; a key that a literal spells and that has no site is
//! listed with none. They fill the view's `template`, `patches` and `immutables`.
//! A section's `links` give each library with its identifier as `linkersymbol`
//! spells it (`source:Name`), the first byte of each 20-byte site in the section
//! (a creation section's include its runtime child's) taken before binding, and
//! its `address` when one was bound, else `null`, with zeros at its sites. They
//! fill the view's `links`; a library without an address gives no view.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

mod collections;
mod derived_abi_variants;
mod derived_method_fields;
mod derived_storage;
mod generic;
mod legacy_storage;
mod member_write;
mod struct_fields;

use hir::{
    anchor::DefKind,
    ast::{
        function::{AssignOp, YulExpr, YulExprKind, YulLitKind, YulStmt, YulStmtKind},
        item::ContractDef,
    },
};

use super::{
    body::{storage_collection_element_ref_ty, ty_is_storage_array, ty_is_storage_collection},
    driver::FunctionInfoKind,
    *,
};

/// A JSON value whose members keep the order they were written in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SailJson {
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<SailJson>),
    Obj(Vec<(String, SailJson)>),
}

impl SailJson {
    fn write(&self, out: &mut String, sorted: bool) {
        match self {
            SailJson::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
            SailJson::Num(value) => out.push_str(&value.to_string()),
            SailJson::Str(value) => write_json_string(out, value),
            SailJson::Arr(items) => {
                out.push('[');
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    item.write(out, sorted);
                }
                out.push(']');
            }
            SailJson::Obj(members) => {
                let mut order = members.iter().collect::<Vec<_>>();
                if sorted {
                    order.sort_by(|left, right| left.0.cmp(&right.0));
                }
                out.push('{');
                for (index, (name, value)) in order.into_iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    write_json_string(out, name);
                    out.push(':');
                    value.write(out, sorted);
                }
                out.push('}');
            }
        }
    }

    fn compact(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, false);
        out
    }
}

fn write_json_string(out: &mut String, value: &str) {
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ch if (' '..='~').contains(&ch) => out.push(ch),
            ch => {
                let mut units = [0u16; 2];
                for unit in ch.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn s(value: impl Into<String>) -> SailJson {
    SailJson::Str(value.into())
}

fn n(value: usize) -> SailJson {
    SailJson::Num(value as u64)
}

fn type_var(index: usize) -> SailJson {
    o(vec![("var", n(index))])
}

fn a(items: Vec<SailJson>) -> SailJson {
    SailJson::Arr(items)
}

fn o(members: Vec<(&str, SailJson)>) -> SailJson {
    SailJson::Obj(
        members
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect(),
    )
}

/// One library's SAIL document.
#[derive(Debug, Clone)]
pub struct SailDocument {
    /// The library: `main`, `std` or an external library's name.
    pub library: String,
    /// The document's text.
    pub text: String,
    /// The hash of the document's content without its `hash` member.
    pub hash: String,
    /// How many functions have a body in the document.
    pub written: usize,
    /// Includes both refused functions and intrinsics defined without a body.
    pub without_body: usize,
    /// Functions whose source bodies could not be represented.
    pub refused: Vec<(String, String)>,
}

impl SailDocument {
    pub const FORMAT: &'static str = "solcore.sail/1";
}

#[derive(Default)]
struct Sections {
    library: String,
    sources: Vec<SailJson>,
    adts: Vec<SailJson>,
    traits: Vec<SailJson>,
    impls: Vec<SailJson>,
    functions: Vec<SailJson>,
    contracts: Vec<SailJson>,
    depends: BTreeSet<String>,
    written: usize,
    refused: Vec<(String, String)>,
}

impl Sections {
    /// Each entry of a list is named apart from the list's other entries, as a
    /// reader of the document looks entries up by name. The compiler refuses
    /// the programs whose names would meet, so a name met twice is the
    /// writer's error.
    fn assert_distinct_names(&self) {
        for (list, entries) in [
            ("adts", &self.adts),
            ("traits", &self.traits),
            ("impls", &self.impls),
            ("functions", &self.functions),
            ("contracts", &self.contracts),
        ] {
            let mut names = BTreeSet::new();
            for entry in entries {
                let SailJson::Obj(fields) = entry else {
                    continue;
                };
                let Some((_, SailJson::Str(name))) = fields.iter().find(|(key, _)| key == "name")
                else {
                    continue;
                };
                assert!(
                    names.insert(name.as_str()),
                    "internal error: the SAIL document of {} names two entries of `{list}` `{name}`",
                    self.library
                );
            }
        }
    }
}

/// Writes the complete std document and the entry's reachable application libraries.
///
/// Each std module is its own inference entry in a database containing only std.
/// `sha256` gives the lowercase hexadecimal SHA-256 of its argument. Documents
/// follow their dependencies in the result.
pub fn sail_documents<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    std_db: &dyn Db,
    sha256: &dyn Fn(&[u8]) -> String,
) -> Vec<SailDocument> {
    let mut pending = vec![std_sections(std_db, sha256)];

    let mut writer = Writer::new(db, module);
    let mut by_library = BTreeMap::<String, Vec<(Vec<String>, Module<'db>)>>::new();
    for &module in &writer.driver.modules {
        let (library, path) = writer.library_of(module.def_id_value(db).file(db));
        if library != "std" {
            by_library.entry(library).or_default().push((path, module));
        }
    }

    for (library, mut modules) in by_library {
        modules.sort_by(|left, right| left.0.cmp(&right.0));
        let mut sections = Sections {
            library,
            ..Default::default()
        };
        writer.used.borrow_mut().clear();
        for (path, module) in modules {
            writer.write_module(&path, module, &mut sections, sha256);
        }
        sections.depends = writer.used.borrow().clone();
        sections.depends.remove(&sections.library);
        pending.push(sections);
    }

    finish_documents(pending, sha256)
}

/// Writes the complete std document alone, as [`sail_documents`] writes it.
pub fn sail_std_document(std_db: &dyn Db, sha256: &dyn Fn(&[u8]) -> String) -> SailDocument {
    let mut documents = finish_documents(vec![std_sections(std_db, sha256)], sha256);
    documents.pop().expect("one document for one library")
}

fn std_sections(std_db: &dyn Db, sha256: &dyn Fn(&[u8]) -> String) -> Sections {
    let mut std = Sections {
        library: "std".to_owned(),
        ..Default::default()
    };
    // The file snapshot is ordered by logical module key.
    for (key, &file) in std_db.module_file_snapshot().files(std_db) {
        let module = parse_file_to_hir(std_db, file).module(std_db);
        let mut writer = Writer::new(std_db, module);
        writer.write_module(&key.logical_path, writer.driver.module, &mut std, sha256);
    }
    std
}

fn finish_documents(
    mut pending: Vec<Sections>,
    sha256: &dyn Fn(&[u8]) -> String,
) -> Vec<SailDocument> {
    let mut hashes = BTreeMap::<String, String>::new();
    let mut documents = Vec::new();
    while !pending.is_empty() {
        // The driver refuses libraries that import each other in a cycle, and
        // a document depends only on libraries its modules reach by imports.
        let ready = pending
            .iter()
            .position(|sections| sections.depends.iter().all(|dep| hashes.contains_key(dep)))
            .unwrap_or_else(|| {
                let libraries = pending
                    .iter()
                    .map(|sections| sections.library.as_str())
                    .collect::<Vec<_>>();
                panic!(
                    "internal error: the SAIL documents of {} depend on each other or on a \
                     library without a document",
                    libraries.join(", ")
                )
            });
        let sections = pending.remove(ready);
        sections.assert_distinct_names();
        let depends = sections
            .depends
            .iter()
            .map(|dep| o(vec![("library", s(dep)), ("hash", s(&hashes[dep]))]))
            .collect::<Vec<_>>();
        let head = vec![
            ("format", s(SailDocument::FORMAT)),
            ("library", s(&sections.library)),
            (
                "compiler",
                s(format!("solcore-rs {}", env!("CARGO_PKG_VERSION"))),
            ),
        ];
        let without_body = sections.functions.len() - sections.written;
        let lists = [
            ("sources", sections.sources),
            ("depends", depends),
            ("adts", sections.adts),
            ("traits", sections.traits),
            ("impls", sections.impls),
            ("functions", sections.functions),
            ("contracts", sections.contracts),
        ];

        let mut canonical = String::new();
        o(head
            .iter()
            .cloned()
            .chain(lists.iter().map(|(name, items)| (*name, a(items.clone()))))
            .collect())
        .write(&mut canonical, true);
        let hash = sha256(canonical.as_bytes());

        let mut text = String::from("{\n");
        for (name, value) in &head {
            text.push_str(&format!(" \"{name}\": {},\n", value.compact()));
        }
        text.push_str(&format!(" \"hash\": {},\n", s(&hash).compact()));
        for (index, (name, items)) in lists.iter().enumerate() {
            text.push_str(&format!(" \"{name}\": ["));
            for (item_index, item) in items.iter().enumerate() {
                text.push_str(if item_index == 0 { "\n  " } else { ",\n  " });
                text.push_str(&item.compact());
            }
            text.push_str(if items.is_empty() { "]" } else { "\n ]" });
            text.push_str(if index + 1 == lists.len() {
                "\n"
            } else {
                ",\n"
            });
        }
        text.push_str("}\n");

        hashes.insert(sections.library.clone(), hash.clone());
        documents.push(SailDocument {
            library: sections.library,
            text,
            hash,
            written: sections.written,
            without_body,
            refused: sections.refused,
        });
    }
    documents
}

/// Why a part of the document is not written: the form it would need.
type Refused = String;
type R<T> = Result<T, Refused>;

fn refuse<T>(form: impl Into<String>) -> R<T> {
    Err(form.into())
}

fn library_name(library: &LibraryId) -> String {
    match library {
        LibraryId::Main => "main".to_owned(),
        LibraryId::Std => "std".to_owned(),
        LibraryId::External(name) => name.clone(),
    }
}

/// `impl#Trait<head>`, with `#n` after it when `n` is not zero.
fn declared_impl_item(head: &str, n: u32) -> String {
    match n {
        0 => format!("impl#{head}"),
        n => format!("impl#{head}#{n}"),
    }
}

struct Writer<'db> {
    driver: Driver<'db>,
    contracts: FxHashMap<DefId<'db>, (Module<'db>, ContractDef<'db>)>,
    /// The definitions made before type checking, each with its contract.
    generated: FxHashMap<DefId<'db>, (GeneratedOriginKind, DefId<'db>)>,
    legacy_storage: bool,
    /// Only accessors called by successfully written bodies of this module.
    accessors: BTreeMap<String, SailJson>,
    /// Callable signatures inferred for the body currently being written.
    closure_tys: FxHashMap<DefId<'db>, Ty<'db>>,
    /// The libraries named while the current document is written.
    used: RefCell<BTreeSet<String>>,
    /// The item of each impl of the program, as [`Self::distinct_impl_items`]
    /// gives it.
    impl_items: FxHashMap<DefId<'db>, String>,
}

impl<'db> Writer<'db> {
    fn new(db: &'db dyn Db, module: Module<'db>) -> Self {
        let driver = Driver::new(db, prepare_module(db, module), SpecializeOptions::default());
        let mut contracts = FxHashMap::default();
        let mut generated = FxHashMap::default();
        for module in &driver.modules {
            for item in module.items(db) {
                if let Item::ContractDef(contract) = item {
                    contracts.insert(contract.def_id_value(db), (*module, *contract));
                }
            }
            let source = parse_file_to_hir(db, module.def_id_value(db).file(db)).module(db);
            for origin in prepare_module(db, source).origins(db).entries() {
                generated.insert(origin.def, (origin.kind, origin.contract));
            }
        }
        let legacy_storage = !driver.adts.keys().any(|def| {
            ["Proxy", "storage"]
                .iter()
                .any(|name| is_canonical_std_def_named(db, *def, name))
        }) && !driver.classes.keys().any(|def| {
            ["StorageSize", "CanStore", "Assign"]
                .iter()
                .any(|name| is_canonical_std_def_named(db, *def, name))
        }) && !driver
            .functions
            .keys()
            .any(|def| is_canonical_std_def_named(db, *def, "storeArrayLit"));
        let mut writer = Self {
            driver,
            contracts,
            generated,
            legacy_storage,
            accessors: BTreeMap::new(),
            closure_tys: FxHashMap::default(),
            used: RefCell::new(BTreeSet::new()),
            impl_items: FxHashMap::default(),
        };
        writer.impl_items = writer.distinct_impl_items();
        writer
    }

    fn write_module(
        &mut self,
        path: &[String],
        module: Module<'db>,
        sections: &mut Sections,
        sha256: &dyn Fn(&[u8]) -> String,
    ) {
        let db = self.db();
        let file = module.def_id_value(db).file(db);
        let content = file.content(db).as_deref().unwrap_or_default();
        sections.sources.push(o(vec![
            ("module", a(path.iter().map(s).collect())),
            ("path", s(format!("{}.sol", path.join("/")))),
            ("hash", s(sha256(content.as_bytes()))),
        ]));
        for item in module.items(db).clone() {
            self.item(module, item, sections);
        }
        self.generic_instances(module, sections);
        self.derived_storage_instances(module, sections);
        self.derived_method_fields_instances(module, sections);
        sections.written += self.accessors.len();
        sections
            .functions
            .extend(std::mem::take(&mut self.accessors).into_values());
    }

    fn db(&self) -> &'db dyn Db {
        self.driver.db
    }

    fn library_of(&self, file: SourceFile) -> (String, Vec<String>) {
        let db = self.db();
        match module_id_for_source_file(db, file) {
            Some(module) => (
                library_name(module.library(db)),
                module.logical_path(db).clone(),
            ),
            None => {
                let path = file.url(db).path().to_owned();
                let stem = path
                    .rsplit('/')
                    .next()
                    .unwrap_or(&path)
                    .trim_end_matches(".sol")
                    .to_owned();
                ("main".to_owned(), vec![stem])
            }
        }
    }

    /// `library:module.path.item`.
    fn def_name(&self, def: DefId<'db>) -> String {
        let db = self.db();
        let (library, path) = self.library_of(def.file(db));
        self.used.borrow_mut().insert(library.clone());
        let mut parts = Vec::new();
        let mut current = Some(def);
        while let Some(def) = current {
            match def.kind(db) {
                DefKind::Module => break,
                DefKind::Instance => parts.push(self.impl_item(def)),
                // The source's constructor, as the function made of its body.
                DefKind::Function
                    if matches!(
                        self.generated.get(&def),
                        Some((GeneratedOriginKind::ContractConstructorInit, _))
                    ) =>
                {
                    parts.push("constructor".to_owned())
                }
                kind => parts.push(
                    def.name(db)
                        .unwrap_or_else(|| format!("{kind:?}").to_lowercase()),
                ),
            }
            current = def.owner(db);
        }
        parts.reverse();
        let path = path.into_iter().chain(parts).collect::<Vec<_>>().join(".");
        format!("{library}:{path}")
    }

    /// The item of an impl in its name.
    fn impl_item(&self, def: DefId<'db>) -> String {
        self.impl_items.get(&def).cloned().unwrap_or_else(|| {
            declared_impl_item(&self.impl_head(def), def.disambiguator(self.db()).as_u32())
        })
    }

    /// Each impl's item: `impl#Trait<head>`, with `#n` after it for the `n`-th
    /// impl of the same module, in source order, whose head prints the same.
    /// Two heads print the same when the source heads are the same, or when two
    /// imported types or two imported traits have one name.
    fn distinct_impl_items(&self) -> FxHashMap<DefId<'db>, String> {
        let db = self.db();
        let mut order = FxHashMap::default();
        for module in &self.driver.modules {
            for item in module.items(db) {
                if let Item::InstanceDef(instance) = item {
                    order.insert(instance.def_id_value(db), order.len());
                }
            }
        }
        let mut owners = FxHashMap::<_, Vec<_>>::default();
        for &def in self.driver.instances.keys() {
            owners
                .entry((def.file(db), def.owner(db)))
                .or_default()
                .push((def, self.impl_head(def)));
        }
        let mut items = FxHashMap::default();
        for mut impls in owners.into_values() {
            impls.sort_by(|(left, left_head), (right, right_head)| {
                (order.get(left), left.disambiguator(db), left_head).cmp(&(
                    order.get(right),
                    right.disambiguator(db),
                    right_head,
                ))
            });
            let mut earlier = FxHashMap::<String, u32>::default();
            for (def, head) in impls {
                let count = earlier.entry(head.clone()).or_default();
                items.insert(def, declared_impl_item(&head, *count));
                *count += 1;
            }
        }
        items
    }

    /// `Trait<head>`, the head's types as the impl was lowered, each declared
    /// type and trait by its own name.
    fn impl_head(&self, def: DefId<'db>) -> String {
        let db = self.db();
        match self.driver.instances.get(&def) {
            Some(info) => match info.head.kind(db) {
                PredKind::InClass { class, main, args } => {
                    let class = match class {
                        ClassId::Builtin(class) => class.name().to_owned(),
                        ClassId::User(class) => class.name(db).unwrap_or_default(),
                    };
                    let tys = std::iter::once(main)
                        .chain(args.iter())
                        .map(|ty| self.head_ty(*ty))
                        .collect::<Vec<_>>()
                        .join(",");
                    format!("{class}<{tys}>")
                }
                _ => def.name(db).unwrap_or_default(),
            },
            None => def.name(db).unwrap_or_default(),
        }
    }

    fn head_ty(&self, ty: Ty<'db>) -> String {
        let db = self.db();
        let list = |tys: &[Ty<'db>]| {
            tys.iter()
                .map(|ty| self.head_ty(*ty))
                .collect::<Vec<_>>()
                .join(",")
        };
        match ty.kind(db) {
            TyKind::Error => "<error>".to_owned(),
            TyKind::Unknown => "_".to_owned(),
            TyKind::BoundVar(var) => format!("${}", var.index),
            TyKind::Named { ctor, args } => {
                let name = match ctor {
                    TyCtor::Builtin(BuiltinTyCtor::Unit) => return "()".to_owned(),
                    TyCtor::Builtin(BuiltinTyCtor::Pair) => return format!("({})", list(args)),
                    TyCtor::Builtin(ctor) => ctor.name().to_owned(),
                    TyCtor::User(user) => user.def.name(db).unwrap_or_default(),
                };
                if args.is_empty() {
                    name
                } else {
                    format!("{name}({})", list(args))
                }
            }
            TyKind::Function { params, ret } => {
                format!("fn({})->{}", list(params), self.head_ty(*ret))
            }
            TyKind::Tuple(elems) => format!("({})", list(elems)),
            TyKind::Comptime(inner) => format!("comptime({})", self.head_ty(*inner)),
        }
    }

    fn ty(&self, ty: Ty<'db>) -> R<SailJson> {
        self.ty_in(ty, &[], &[])
    }

    fn ty_in(&self, ty: Ty<'db>, closures: &[DefId<'db>], subst: &[SailJson]) -> R<SailJson> {
        let db = self.db();
        let nested = |ty| self.ty_in(ty, closures, subst);
        let bound = |index| subst.get(index).cloned().unwrap_or_else(|| type_var(index));
        let list = |tys: &[Ty<'db>]| {
            tys.iter()
                .copied()
                .map(nested)
                .collect::<R<Vec<_>>>()
                .map(a)
        };
        let builtin = |name: &str| Ok(o(vec![("builtin", s(name))]));
        match ty.kind(db) {
            TyKind::Error => refuse("a type that is an error"),
            TyKind::Unknown => refuse("a type that is not known"),
            TyKind::BoundVar(var) => Ok(bound(var.index as usize)),
            TyKind::Named { ctor, args } => match ctor {
                TyCtor::Builtin(BuiltinTyCtor::Word) => builtin("word"),
                TyCtor::Builtin(BuiltinTyCtor::Unit) => builtin("unit"),
                TyCtor::Builtin(BuiltinTyCtor::Bool) => builtin("bool"),
                TyCtor::Builtin(BuiltinTyCtor::String) => builtin("string"),
                TyCtor::Builtin(BuiltinTyCtor::Integer) => builtin("integer"),
                TyCtor::Builtin(BuiltinTyCtor::Pair) => Ok(o(vec![("pair", list(args)?)])),
                TyCtor::Builtin(BuiltinTyCtor::Sum) => Ok(o(vec![("sum", list(args)?)])),
                TyCtor::User(user) if let Some(signature) = self.closure_tys.get(&user.def) => {
                    if closures.contains(&user.def) {
                        return refuse("a recursive callable signature");
                    }
                    let mut path = closures.to_vec();
                    path.push(user.def);
                    self.ty_in(*signature, &path, subst)
                }
                TyCtor::User(user) => match user.kind {
                    UserTyCtorKind::Adt => {
                        // A contract's ADT can only be named in that contract.
                        // The contract's parameters are the first binders both
                        // there and at each use. The semantic type supplies the rest.
                        let name = self.def_name(user.def);
                        let captured = user
                            .def
                            .owner(db)
                            .and_then(|owner| self.contracts.get(&owner))
                            .map_or(0, |(_, contract)| contract.ty_param_elems(db).len());
                        let all = (0..captured)
                            .map(|i| Ok(bound(i)))
                            .chain(args.iter().copied().map(nested))
                            .collect::<R<_>>()?;
                        Ok(o(vec![("adt", s(name)), ("args", a(all))]))
                    }
                    UserTyCtorKind::Alias => {
                        // Inferred signatures are normalized, but an explicit proxy or
                        // constructor annotation can still contain a source alias.
                        let module = parse_file_to_hir(db, user.def.file(db)).module(db);
                        let resolution = self
                            .driver
                            .try_module_resolution(module)
                            .ok_or("the defining module of a type alias is unavailable")?;
                        let expanded = hir_ty::normalize_ty_aliases(
                            db,
                            module,
                            &resolution.item_resolutions,
                            ty,
                        );
                        if !expanded.errors.is_empty() || expanded.value == ty {
                            return refuse("a type alias could not be expanded");
                        }
                        nested(expanded.value)
                    }
                    UserTyCtorKind::Contract => Ok(o(vec![
                        ("contract", s(self.def_name(user.def))),
                        ("args", list(args)?),
                    ])),
                },
            },
            TyKind::Function { params, ret } => Ok(o(vec![(
                "fn",
                o(vec![("params", list(params)?), ("ret", nested(*ret)?)]),
            )])),
            TyKind::Tuple(elems) => match elems.split_first() {
                None => builtin("unit"),
                Some((head, [])) => nested(*head),
                Some((head, tail)) => Ok(o(vec![(
                    "pair",
                    a(vec![nested(*head)?, nested(Ty::tuple(db, tail.to_vec()))?]),
                )])),
            },
            TyKind::Comptime(inner) => Ok(o(vec![("comptime", nested(*inner)?)])),
        }
    }

    fn tys(&self, tys: &[Ty<'db>]) -> R<SailJson> {
        Ok(a(tys
            .iter()
            .map(|ty| self.ty(*ty))
            .collect::<R<Vec<_>>>()?))
    }

    fn pred(&self, pred: Pred<'db>) -> R<SailJson> {
        let db = self.db();
        match pred.kind(db) {
            PredKind::InClass { class, main, args } => Ok(o(vec![
                (
                    "trait",
                    match class {
                        ClassId::Builtin(class) => o(vec![("builtin", s(class.name()))]),
                        ClassId::User(class) => s(self.def_name(*class)),
                    },
                ),
                ("main", self.ty(*main)?),
                ("args", self.tys(args)?),
            ])),
            PredKind::Eq { .. } => refuse("an equality between types as an assumption"),
            PredKind::Error => refuse("an assumption that is an error"),
        }
    }

    fn preds(&self, preds: &[Pred<'db>]) -> R<SailJson> {
        Ok(a(preds
            .iter()
            .map(|pred| self.pred(*pred))
            .collect::<R<Vec<_>>>()?))
    }

    fn origin(&self, def: DefId<'db>) -> SailJson {
        match self.generated.get(&def) {
            None | Some((GeneratedOriginKind::ContractConstructorInit, _)) => {}
            Some((kind, contract)) => {
                return o(vec![(
                    "generated",
                    o(vec![
                        ("kind", s(format!("{kind:?}"))),
                        ("from", s(self.def_name(*contract))),
                    ]),
                )]);
            }
        }
        let (_, path) = self.library_of(def.file(self.db()));
        o(vec![(
            "source",
            o(vec![("module", a(path.iter().map(s).collect()))]),
        )])
    }

    fn type_var_names(&self, vars: &[hir_nameres::TypeVarBinding<'db>]) -> SailJson {
        a(vars
            .iter()
            .map(|var| s(ident_text(self.db(), &var.name)))
            .collect())
    }

    fn item(&mut self, module: Module<'db>, item: Item<'db>, sections: &mut Sections) {
        let db = self.db();
        match item {
            Item::FunctionDef(function) => {
                let function = self.function(function.def_id_value(db), sections);
                sections.functions.push(function);
            }
            Item::ContractDef(contract) => {
                let inherited =
                    type_var_bindings(contract.def_id_value(db), contract.ty_param_elems(db));
                let entry = self.contract(module, contract, sections);
                sections.contracts.push(entry);
                for item in contract.items(db).clone() {
                    match item {
                        ContractItem::FunctionDef(function) => {
                            let function = self.function(function.def_id_value(db), sections);
                            sections.functions.push(function);
                        }
                        ContractItem::AdtDef(adt) => {
                            let adt = self.adt(module, adt, &inherited);
                            sections.adts.push(adt);
                        }
                        ContractItem::TypeAlias(_) | ContractItem::Error { .. } => {}
                    }
                }
            }
            Item::InstanceDef(instance) => {
                sections.impls.push(self.instance(module, instance));
                for method in instance.methods(db).clone() {
                    let function = self.function(method.def_id_value(db), sections);
                    sections.functions.push(function);
                }
            }
            Item::AdtDef(adt) => {
                let adt = self.adt(module, adt, &[]);
                sections.adts.push(adt);
            }
            Item::ClassDef(class) => {
                let class = self.class(module, class);
                sections.traits.push(class);
            }
            Item::TypeAlias(_)
            | Item::Import(_)
            | Item::Export(_)
            | Item::Pragma(_)
            | Item::Error { .. } => {}
        }
    }

    fn adt(
        &mut self,
        module: Module<'db>,
        adt: AdtDef<'db>,
        inherited: &[hir_nameres::TypeVarBinding<'db>],
    ) -> SailJson {
        let db = self.db();
        let def = adt.def_id_value(db);
        let mut type_vars = inherited.to_vec();
        type_vars.extend(type_var_bindings(def, adt.ty_param_elems(db)));
        let mut members = vec![
            ("name", s(self.def_name(def))),
            ("typeParams", self.type_var_names(&type_vars)),
            (
                "derives",
                a(adt
                    .derives(db)
                    .iter()
                    .map(|derive| s(ident_text(db, derive)))
                    .collect()),
            ),
        ];
        match self.adt_ctors(module, adt, &type_vars) {
            Ok(ctors) => members.push(("ctors", ctors)),
            Err(form) => members.push(("refused", s(form))),
        }
        o(members)
    }

    fn adt_ctors(
        &self,
        module: Module<'db>,
        adt: AdtDef<'db>,
        type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) -> R<SailJson> {
        let db = self.db();
        let Some(resolution) = self.driver.try_module_resolution(module) else {
            return refuse("a module without name resolution");
        };
        let lowerer = TypeLowering::from_item_resolutions(
            db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(type_vars),
        );
        let mut normalizer = AliasNormalizer::new(db, module, &resolution.item_resolutions);
        let mut ctors = Vec::new();
        for ctor in adt.ctors(db) {
            let lowered = lowerer.lower_adt_ctor(adt, ctor);
            let scheme = normalizer.normalize_scheme(lowered.scheme);
            let fields = match scheme.body(db).ty(db).kind(db) {
                TyKind::Function { params, .. } => params.clone(),
                _ => Vec::new(),
            };
            let mut members = vec![
                ("name", s(ident_text(db, &ctor.name))),
                ("fields", self.tys(&fields)?),
            ];
            if let Some(names) = &ctor.field_names {
                members.push((
                    "fieldNames",
                    a(names.iter().map(|name| s(ident_text(db, name))).collect()),
                ));
            }
            ctors.push(o(members));
        }
        Ok(a(ctors))
    }

    fn class(&mut self, module: Module<'db>, class: hir::ast::item::ClassDef<'db>) -> SailJson {
        let db = self.db();
        let def = class.def_id_value(db);
        let class_vars = type_var_bindings(def, class.type_var_elems(db));
        let mut members = vec![
            ("name", s(self.def_name(def))),
            ("typeParams", self.type_var_names(&class_vars)),
        ];
        match self.class_parts(module, class, &class_vars) {
            Ok(parts) => members.extend(parts),
            Err(form) => members.push(("refused", s(form))),
        }
        o(members)
    }

    fn class_parts(
        &self,
        module: Module<'db>,
        class: hir::ast::item::ClassDef<'db>,
        class_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) -> R<Vec<(&'static str, SailJson)>> {
        let db = self.db();
        let Some(resolution) = self.driver.try_module_resolution(module) else {
            return refuse("a module without name resolution");
        };
        let mut normalizer = AliasNormalizer::new(db, module, &resolution.item_resolutions);
        let lowerer = TypeLowering::from_item_resolutions(
            db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(class_vars),
        );
        let head = normalizer.normalize_pred(lowerer.lower_pred(class.head(db)));
        let supers = class
            .super_preds(db)
            .iter()
            .map(|pred| normalizer.normalize_pred(lowerer.lower_pred(*pred)))
            .collect::<Vec<_>>();
        let mut methods = Vec::new();
        for sig in class.methods(db) {
            let type_vars = hir_ty::class_method_type_vars(db, class, sig);
            let lowerer = TypeLowering::from_item_resolutions(
                db,
                &resolution.item_resolutions,
                BinderEnv::from_type_vars(&type_vars),
            );
            let scheme = normalizer.normalize_scheme(lowerer.lower_class_method(class, sig));
            let body = scheme.body(db);
            let TyKind::Function { params, ret } = body.ty(db).kind(db) else {
                return refuse("a method whose type is not a function's");
            };
            let names = param_names(db, sig.params.atom());
            let params = names
                .iter()
                .zip(params)
                .map(|(name, ty)| Ok(o(vec![("name", s(name)), ("ty", self.ty(*ty)?)])))
                .collect::<R<Vec<_>>>()?;
            methods.push(o(vec![
                ("name", s(ident_text(db, &sig.name))),
                (
                    "typeParams",
                    self.type_var_names(&type_vars[class_vars.len()..]),
                ),
                ("preds", self.preds(&body.preds(db)[1..])?),
                ("params", a(params)),
                ("ret", self.ty(*ret)?),
            ]));
        }
        Ok(vec![
            ("head", self.pred(head)?),
            ("supers", self.preds(&supers)?),
            ("methods", a(methods)),
        ])
    }

    fn std_class(&self, name: &str) -> R<DefId<'db>> {
        let db = self.db();
        match self
            .driver
            .classes
            .keys()
            .find(|def| is_canonical_std_def_named(db, **def, name))
        {
            Some(def) => Ok(*def),
            None => refuse(format!("std's trait {name}, not reachable")),
        }
    }

    fn std_adt_ty(&self, name: &str, args: Vec<Ty<'db>>) -> R<(DefId<'db>, Ty<'db>)> {
        let db = self.db();
        match self
            .driver
            .adts
            .keys()
            .find(|def| is_canonical_std_def_named(db, **def, name))
        {
            Some(def) => Ok((
                *def,
                Ty::named(
                    db,
                    TyCtor::User(UserTyCtor {
                        def: *def,
                        kind: UserTyCtorKind::Adt,
                    }),
                    args,
                ),
            )),
            None => refuse(format!("std's type {name}, not reachable")),
        }
    }

    /// The assumption a trait's method needs when it is used at `callee_ty`.
    fn method_pred(&self, class: DefId<'db>, method: &str, callee_ty: Ty<'db>) -> R<Pred<'db>> {
        let db = self.db();
        let Some(info) = self.driver.classes.get(&class) else {
            return refuse("a trait that is not indexed");
        };
        let Some(sig) = info
            .class
            .methods(db)
            .iter()
            .find(|candidate| ident_text(db, &candidate.name) == method)
        else {
            return refuse(format!("the method {method}, not in its trait"));
        };
        let Some(resolution) = self.driver.try_module_resolution(info.module) else {
            return refuse("a module without name resolution");
        };
        let type_vars = hir_ty::class_method_type_vars(db, info.class, sig);
        let lowerer = TypeLowering::from_item_resolutions(
            db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        let mut normalizer = AliasNormalizer::new(db, info.module, &resolution.item_resolutions);
        let scheme = normalizer.normalize_scheme(lowerer.lower_class_method(info.class, sig));
        let mut subst = TySubst::default();
        if !subst.match_ty(db, scheme.body(db).ty(db), callee_ty) {
            return refuse(format!("the method {method} at a type that is not its own"));
        }
        match scheme.body(db).preds(db).first() {
            Some(pred) => Ok(subst.apply_pred(db, *pred)),
            None => refuse("a method without its trait's assumption"),
        }
    }

    /// The evidence of an assumption without type parameters.
    fn solve(&self, env: hir_ty::TraitEnvId<'db>, pred: Pred<'db>) -> R<LogicalEvidence<'db>> {
        let db = self.db();
        if !pred_is_closed(db, pred) {
            let report = hir_ty::solve_report(db, env, canonical_goal(db, pred));
            if !report.exhausted
                && report.undecided_default.is_none()
                && let Solution::Unique { subst, evidence } = report.solution
                && hir_ty::solver::solver_answer_is_closed_over_goal(
                    db, pred, env, &subst, &evidence,
                )
            {
                return Ok(evidence);
            }
            return refuse("no uniform evidence for a generic collection or storage operation");
        }
        match solve(db, env, canonical_goal(db, pred)) {
            Solution::Unique { evidence, .. } => Ok(evidence),
            Solution::Ambiguous { .. } => refuse("a place in storage with more than one impl"),
            Solution::NoSolution => refuse("a place in storage without an impl"),
        }
    }

    fn instantiated_function(
        &self,
        def: DefId<'db>,
        scheme: hir_ty::TyScheme<'db>,
        args: &[Ty<'db>],
        evidence: Vec<SailJson>,
    ) -> R<SailJson> {
        let db = self.db();
        let name = self.def_name(def);
        if args.len() != scheme.binder_count(db) as usize {
            return refuse(format!("missing type arguments for {name}"));
        }
        let ty_args = args
            .iter()
            .map(|&ty| self.ty(ty))
            .collect::<R<Vec<_>>>()
            .map_err(|why| format!("type arguments of {name}: {why}"))?;
        // Argument expressions can have undergone coercions, e.g. at a comptime
        // parameter. Instantiate the declaration as we write it, including the
        // contract arguments of any ADT in its signature.
        let ty = self.ty_in(scheme.body(db).ty(db), &[], &ty_args)?;
        Ok(node(
            "fn",
            vec![
                ("name", s(name)),
                ("tyArgs", a(ty_args)),
                ("evidence", a(evidence)),
                ("ty", ty),
            ],
        ))
    }

    fn contract_of(&self, contract: DefId<'db>) -> R<(Module<'db>, ContractDef<'db>)> {
        self.contracts
            .get(&contract)
            .copied()
            .ok_or_else(|| "a field of a contract that is not indexed".to_owned())
    }

    fn field_tys(&self, module: Module<'db>, contract: ContractDef<'db>) -> R<Vec<Ty<'db>>> {
        let db = self.db();
        if contract.fields(db).is_empty() {
            return Ok(vec![]);
        }
        let def = contract.def_id_value(db);
        let vars = type_var_bindings(def, contract.ty_param_elems(db));
        let Some(resolution) = self.driver.try_module_resolution(module) else {
            return refuse("a module without name resolution");
        };
        let lowerer = TypeLowering::from_item_resolutions(
            db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(&vars),
        );
        let mut normalizer = AliasNormalizer::new(db, module, &resolution.item_resolutions);
        let fields: Vec<_> = contract
            .fields(db)
            .iter()
            .map(|field| normalizer.normalize_ty(lowerer.lower_field(field).ty))
            .collect();
        // A layout has no type parameters. Even a closed semantic type
        // takes the contract's arguments in SAIL if it names one of its ADTs.
        if !vars.is_empty()
            && fields
                .iter()
                .any(|&ty| !ty_is_closed(db, ty) || self.mentions_contract_adt(ty, def))
        {
            return refuse("a field of a contract with type parameters");
        }
        Ok(fields)
    }

    fn mentions_contract_adt(&self, ty: Ty<'db>, contract: DefId<'db>) -> bool {
        let db = self.db();
        let nested = |&ty| self.mentions_contract_adt(ty, contract);
        match ty.kind(db) {
            TyKind::Named { ctor, args } => {
                matches!(ctor, TyCtor::User(user) if user.kind == UserTyCtorKind::Adt
                    && user.def.owner(db) == Some(contract))
                    || args.iter().any(nested)
            }
            TyKind::Function { params, ret } => params.iter().any(nested) || nested(ret),
            TyKind::Tuple(elems) => elems.iter().any(nested),
            TyKind::Comptime(inner) => nested(inner),
            TyKind::BoundVar(_) | TyKind::Unknown | TyKind::Error => false,
        }
    }

    fn field_ref_name(&self, contract: ContractDef<'db>, index: usize) -> String {
        let db = self.db();
        let field = contract
            .fields(db)
            .get(index)
            .map(|field| ident_text(db, field.name()))
            .unwrap_or_default();
        format!("{}.{field}.ref", self.def_name(contract.def_id_value(db)))
    }

    /// The generated function that returns a field's place: a `storage` at
    /// the slot after the fields before it.
    fn field_ref_body(
        &self,
        module: Module<'db>,
        tys: &[Ty<'db>],
        index: usize,
    ) -> R<(SailJson, SailJson)> {
        let (place, ty) = self.storage_place(module, &tys[..index], tys[index])?;
        Ok((
            self.ty(ty)?,
            a(vec![node("return", vec![("value", place)])]),
        ))
    }

    fn storage_place(
        &self,
        module: Module<'db>,
        prefix: &[Ty<'db>],
        field: Ty<'db>,
    ) -> R<(SailJson, Ty<'db>)> {
        let db = self.db();
        let word = Ty::word(db);
        let offset_ty = prefix.iter().rev().fold(Ty::unit(db), |tail, head| {
            Ty::named(db, TyCtor::Builtin(BuiltinTyCtor::Pair), vec![*head, tail])
        });
        let (proxy, proxy_ty) = self.std_adt_ty("Proxy", vec![offset_ty])?;
        let (storage, storage_ty) = self.std_adt_ty("storage", vec![field])?;
        let size_ty = Ty::function(db, vec![proxy_ty], word);
        let class = self.std_class("StorageSize")?;
        let Some(env) = self.driver.try_module_trait_env(module) else {
            return refuse("a module without a trait environment");
        };
        let evidence = self.solve(env, self.method_pred(class, "size", size_ty)?)?;
        let closed = BodyEvidence {
            w: self,
            givens: &[],
            instance: None,
        };
        let size = node(
            "call",
            vec![
                (
                    "callee",
                    node(
                        "method",
                        vec![
                            ("trait", s(self.def_name(class))),
                            ("method", s("size")),
                            ("evidence", closed.evidence(&evidence)?),
                            ("own", a(vec![])),
                            ("ty", self.ty(size_ty)?),
                        ],
                    ),
                ),
                (
                    "args",
                    a(vec![self.ctor_node(proxy, 0, self.ty(proxy_ty)?)]),
                ),
                ("ty", self.ty(word)?),
            ],
        );
        let place = node(
            "call",
            vec![
                (
                    "callee",
                    self.ctor_node(
                        storage,
                        0,
                        self.ty(Ty::function(db, vec![word], storage_ty))?,
                    ),
                ),
                ("args", a(vec![size])),
                ("ty", self.ty(storage_ty)?),
            ],
        );
        Ok((place, storage_ty))
    }

    fn ctor_node(&self, adt: DefId<'db>, index: usize, ty: SailJson) -> SailJson {
        let db = self.db();
        let name = self
            .driver
            .adts
            .get(&adt)
            .and_then(|info| info.adt.ctors(db).get(index))
            .map(|ctor| ident_text(db, &ctor.name))
            .unwrap_or_default();
        node(
            "ctor",
            vec![
                ("adt", s(self.def_name(adt))),
                ("index", n(index)),
                ("name", s(name)),
                ("ty", ty),
            ],
        )
    }

    fn contract(
        &mut self,
        module: Module<'db>,
        contract: ContractDef<'db>,
        sections: &mut Sections,
    ) -> SailJson {
        let db = self.db();
        let def = contract.def_id_value(db);
        let name = self.def_name(def);
        let mut members = vec![("name", s(&name))];
        match self.field_tys(module, contract) {
            Ok(tys) => {
                let mut fields = Vec::new();
                for (index, field) in contract.fields(db).iter().enumerate() {
                    let field_name = ident_text(db, field.name());
                    let ref_name = self.field_ref_name(contract, index);
                    let mut function = vec![
                        ("name", s(&ref_name)),
                        (
                            "origin",
                            o(vec![(
                                "generated",
                                o(vec![
                                    ("kind", s("fieldRef")),
                                    ("from", s(format!("{name}.{field_name}"))),
                                ]),
                            )]),
                        ),
                        ("typeParams", a(vec![])),
                        ("preds", a(vec![])),
                        ("params", a(vec![])),
                    ];
                    let body = if self.legacy_storage {
                        self.legacy_field_ref(index)
                    } else {
                        self.field_ref_body(module, &tys, index)
                    };
                    match body {
                        Ok((ret, body)) => {
                            function.push(("ret", ret));
                            function.push(("body", body));
                            sections.written += 1;
                        }
                        Err(form) => {
                            function.push(("refused", s(&form)));
                            sections.refused.push((ref_name.clone(), form));
                        }
                    }
                    sections.functions.push(o(function));
                    let mut entry = vec![("name", s(field_name))];
                    if let Ok(ty) = self.ty(tys[index]) {
                        entry.push(("ty", ty));
                    }
                    entry.push(("ref", s(ref_name)));
                    fields.push(o(entry));
                }
                members.push(("fields", a(fields)));
            }
            Err(form) => members.push(("refused", s(form))),
        }
        let surface = hir_ty::contract_dispatch_surface_for_module(db, module, contract);
        let mut made = self
            .generated
            .iter()
            .filter(|(made, (_, of))| *of == def && made.kind(db) == DefKind::Function)
            .filter_map(|(made, (kind, _))| {
                let member = match kind {
                    GeneratedOriginKind::ContractConstructorInit => "constructor",
                    GeneratedOriginKind::ContractDeploymentMain => "deploy",
                    GeneratedOriginKind::ContractDispatchMain => "runtime",
                    _ => return None,
                };
                Some((member, s(self.def_name(*made))))
            })
            .collect::<Vec<_>>();
        made.sort_by_key(|(member, _)| *member);
        members.extend(made);
        if let DispatchFallback::Explicit { def, payable, .. } = surface.fallback {
            members.push((
                "fallback",
                o(vec![
                    ("function", s(self.def_name(def))),
                    ("payable", SailJson::Bool(payable)),
                ]),
            ));
        }
        members.push((
            "methods",
            a(surface
                .methods
                .iter()
                .map(|method| {
                    o(vec![
                        ("name", s(&method.name)),
                        ("function", s(self.def_name(method.def))),
                        ("selector", s(method.selector.to_hex())),
                        ("signature", s(&method.signature)),
                        ("payable", SailJson::Bool(method.payable)),
                    ])
                })
                .collect()),
        ));
        o(members)
    }

    fn instance_supers(
        &self,
        module: Module<'db>,
        info: &driver::InstanceInfo<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let goals = hir_ty::solver::declared_superclass_predicates(db, info.head)
            .ok_or("a superclass without its trait declaration")?;
        if goals.is_empty() {
            return Ok(a(Vec::new()));
        }
        let base = self
            .driver
            .try_module_trait_env(module)
            .ok_or("an impl without a trait environment")?;
        let env = trait_env_with_givens(db, base, info.preds.clone());
        let writer = BodyEvidence {
            w: self,
            givens: &info.preds,
            instance: None,
        };
        let mut supers = Vec::new();
        for goal in goals {
            // An explicit prerequisite already carries the selected dictionary.
            if let Some(index) = info.preds.iter().position(|given| *given == goal) {
                supers.push(o(vec![("given", n(index))]));
                continue;
            }
            let report = hir_ty::solve_report(db, env, canonical_goal(db, goal));
            if let Some(choice) = report.undecided_default {
                return refuse(format!(
                    "superclass {} depends on the instantiation (candidate {})",
                    self.pred(goal)?.compact(),
                    self.def_name(choice.competitor),
                ));
            }
            match report.solution {
                Solution::Unique { subst, evidence }
                    if !report.exhausted
                        && hir_ty::solver::solver_answer_is_closed_over_goal(
                            db, goal, env, &subst, &evidence,
                        ) =>
                {
                    supers.push(writer.evidence(&evidence)?)
                }
                _ => {
                    return refuse(format!(
                        "no unique generic proof for superclass {}",
                        self.pred(goal)?.compact()
                    ));
                }
            }
        }
        Ok(a(supers))
    }

    fn instance(&mut self, module: Module<'db>, instance: InstanceDef<'db>) -> SailJson {
        let db = self.db();
        let def = instance.def_id_value(db);
        let type_vars = type_var_bindings(def, instance.type_var_elems(db));
        let name = self.def_name(def);
        let mut members = vec![
            ("name", s(&name)),
            ("typeParams", self.type_var_names(&type_vars)),
        ];
        let declaration = (|| -> R<()> {
            let info = self
                .driver
                .instances
                .get(&def)
                .ok_or("an impl whose head cannot be lowered")?;
            members.push(("preds", self.preds(&info.preds)?));
            members.push(("head", self.pred(info.head)?));
            members.push(("supers", self.instance_supers(module, info)?));
            Ok(())
        })();
        if let Err(reason) = declaration {
            members.push(("refused", s(reason)));
        }
        members.push(("default", SailJson::Bool(instance.default_kw(db).is_some())));
        members.push((
            "methods",
            a(instance
                .methods(db)
                .iter()
                .map(|method| {
                    o(vec![
                        ("method", s(ident_text(db, &method.sig(db).name))),
                        ("function", s(self.def_name(method.def_id_value(db)))),
                    ])
                })
                .collect()),
        ));
        members.push(("origin", self.origin(def)));
        o(members)
    }

    fn function(&mut self, def: DefId<'db>, sections: &mut Sections) -> SailJson {
        let name = self.def_name(def);
        let mut members = vec![("name", s(&name)), ("origin", self.origin(def))];
        let Some(info) = self.driver.functions.get(&def).cloned() else {
            members.push(("refused", s("a function that is not indexed")));
            sections
                .refused
                .push((name, "a function that is not indexed".to_owned()));
            return o(members);
        };
        let (parts, outcome) = self.function_parts(&info);
        members.extend(parts);
        match outcome {
            Ok(Some(body)) => {
                members.push(("body", body));
                sections.written += 1;
            }
            Ok(None) => {}
            Err(form) => {
                members.push(("refused", s(&form)));
                sections.refused.push((name, form));
            }
        }
        o(members)
    }

    /// A function's signature, and its body or the form refused in it.
    fn function_parts(
        &mut self,
        info: &FunctionInfo<'db>,
    ) -> (Vec<(&'static str, SailJson)>, R<Option<SailJson>>) {
        let db = self.db();
        let mut parts = vec![("typeParams", self.type_var_names(&info.type_vars))];
        let Some(lowered) = self.driver.try_lower_normalized_function(info) else {
            return (parts, refuse("a signature that cannot be lowered"));
        };
        // The assumptions in scope: the impl's, then the function's own.
        let mut givens = match &info.kind {
            FunctionInfoKind::InstanceMethod { instance, .. } => self
                .driver
                .instances
                .get(instance)
                .map(|instance| instance.preds.clone())
                .unwrap_or_default(),
            FunctionInfoKind::Source | FunctionInfoKind::Contract => Vec::new(),
        };
        givens.extend(lowered.scheme.body(db).preds(db).iter().copied());

        let sig = info.function.sig(db);
        let names = param_names(db, sig.params.atom());
        let header = (|| {
            let params = names
                .iter()
                .zip(sig.params.atom())
                .zip(&lowered.params)
                .map(|((name, param), ty)| {
                    Ok(o(vec![
                        ("name", s(name)),
                        ("ty", self.ty(*ty)?),
                        (
                            "comptime",
                            SailJson::Bool(param_comptime(param) || ty_is_comptime(db, *ty)),
                        ),
                    ]))
                })
                .collect::<R<Vec<_>>>()?;
            Ok((self.preds(&givens)?, a(params), self.ty(lowered.ret)?))
        })();
        match header {
            Ok((preds, params, ret)) => {
                parts.push(("preds", preds));
                parts.push(("params", params));
                parts.push(("ret", ret));
            }
            Err(form) => return (parts, Err(form)),
        }

        if let MonoCallOrigin::Builtin(intrinsic) = self
            .driver
            .call_origin_for_def(info.function.def_id_value(db))
        {
            parts.push(("intrinsic", s(ident_text(db, &sig.name))));
            if matches!(
                intrinsic,
                MonoIntrinsic::ConcatLit
                    | MonoIntrinsic::StrlenLit
                    | MonoIntrinsic::KeccakLit
                    | MonoIntrinsic::KeccakWordLit
                    | MonoIntrinsic::RevertLit
            ) {
                return (parts, Ok(None));
            }
        }
        let Some(body) = info.body else {
            return (parts, refuse("a function without a body"));
        };
        let outcome = self.body(info, body, &lowered, givens).map(Some);
        (parts, outcome)
    }

    fn body(
        &mut self,
        info: &FunctionInfo<'db>,
        body: FuncBody<'db>,
        lowered: &LoweredFunction<'db>,
        givens: Vec<Pred<'db>>,
    ) -> R<SailJson> {
        let db = self.db();
        let Some(body_map) = self.driver.body_resolution_for(body).cloned() else {
            return refuse("a body without name resolution");
        };
        let pre = hir_ty::pre_typeck_desugar_body_tree(db, body);
        let Some(result) =
            self.driver
                .try_infer_result(info, body, &body_map, lowered, pre.clone())
        else {
            return refuse("a body without an inference result");
        };
        let mut index = BodyIndex::new(db, &result, &body_map);
        let Some(module_env) = self.driver.try_module_trait_env(info.module) else {
            return refuse("a module without a trait environment");
        };
        self.closure_tys = std::mem::take(&mut index.closure_tys);
        let env = trait_env_with_givens(db, module_env, self.driver.function_givens(info, lowered));
        let assembly = body_map
            .assembly
            .iter()
            .map(|entry| (entry.reference(), entry.resolution.clone()))
            .collect();
        let mut writer = BodyWriter {
            w: self,
            info,
            root: body,
            result: &result,
            index,
            pre: &pre,
            givens,
            env,
            assembly,
            locals: FxHashMap::default(),
            places: Vec::new(),
            compound_reads: FxHashMap::default(),
            accessors: BTreeMap::new(),
        };
        let prefix = body.field_initializer_count(db);
        let stmts = body
            .top_level_stmts(db)
            .iter()
            .enumerate()
            .map(|(index, &stmt)| writer.stmt(body, stmt, index < prefix))
            .collect::<R<Vec<_>>>();
        if stmts.is_ok() {
            self.accessors.extend(writer.accessors);
        }
        self.closure_tys.clear();
        stmts.map(a)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum LocalKey<'db> {
    Let(FuncBody<'db>, Id<Stmt<'db>>),
    Pat(FuncBody<'db>, Id<Pat<'db>>),
    /// A lambda's parameter.
    Param(FuncBody<'db>, u32),
    Member(FuncBody<'db>, Id<Expr<'db>>, member_write::Temporary),
    /// The place an assignment to an index writes to, kept for the statement.
    Place(FuncBody<'db>, Id<Expr<'db>>),
    SavedBase(FuncBody<'db>, Id<Expr<'db>>),
    SavedValue(FuncBody<'db>, Id<Expr<'db>>),
    IndexKey(FuncBody<'db>, Id<Expr<'db>>),
}

struct BodyWriter<'a, 'db> {
    w: &'a Writer<'db>,
    info: &'a FunctionInfo<'db>,
    root: FuncBody<'db>,
    result: &'a InferenceResult<'db>,
    index: BodyIndex<'db>,
    pre: &'a [BodyPreTypeckDesugarPlan<'db>],
    /// The assumptions in scope, in the document's order.
    givens: Vec<Pred<'db>>,
    /// The trait environment the body was inferred in.
    env: hir_ty::TraitEnvId<'db>,
    assembly: FxHashMap<SpannedElem<'db, Ident<'db>>, hir_nameres::Resolution<'db>>,
    locals: FxHashMap<LocalKey<'db>, usize>,
    /// The places kept by the assignments being written: the target's span,
    /// the place's type and the local that holds it.
    places: Vec<(Span<'db>, Ty<'db>, SailJson)>,
    /// The parser's copy of a compound assignment target reads the saved operands.
    compound_reads: FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), SailJson>,
    accessors: BTreeMap<String, SailJson>,
}

fn node(kind: &str, members: Vec<(&str, SailJson)>) -> SailJson {
    let mut all = vec![("k", s(kind))];
    all.extend(members);
    o(all)
}

fn bin_op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitXor => "^",
        BinOp::BitOr => "|",
        BinOp::Eq => "==",
        BinOp::NotEq => "!=",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::LtEq => "<=",
        BinOp::GtEq => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::UncheckedAdd => "unchecked +",
        BinOp::UncheckedSub => "unchecked -",
        BinOp::UncheckedMul => "unchecked *",
        BinOp::UncheckedDiv => "unchecked /",
        BinOp::UncheckedMod => "unchecked %",
        BinOp::Error => "<error>",
    }
}

fn builtin_ctor(ctor: hir_nameres::BuiltinCtor) -> &'static str {
    match ctor {
        hir_nameres::BuiltinCtor::True => "true",
        hir_nameres::BuiltinCtor::False => "false",
        hir_nameres::BuiltinCtor::Unit => "unit",
        hir_nameres::BuiltinCtor::Pair => "pair",
        hir_nameres::BuiltinCtor::Inl => "inl",
        hir_nameres::BuiltinCtor::Inr => "inr",
    }
}

/// The signed mathematical value before conversion by the literal's `Int` instance.
fn decimal(text: &str) -> R<String> {
    let (negative, text) = match text.strip_prefix('-') {
        Some(magnitude) => (true, magnitude),
        None => (false, text),
    };
    let digits = text.replace('_', "");
    let (radix, digits) = match digits
        .strip_prefix("0x")
        .or_else(|| digits.strip_prefix("0X"))
    {
        Some(hex) => (16u64, hex.to_owned()),
        None => (10u64, digits),
    };
    if digits.is_empty() {
        return refuse("a literal without digits");
    }
    // Little-endian limbs in base 10^9.
    let mut limbs = vec![0u64];
    for digit in digits.chars() {
        let Some(digit) = digit.to_digit(radix as u32) else {
            return refuse("a literal that is not a number");
        };
        let mut carry = u64::from(digit);
        for limb in &mut limbs {
            let value = *limb * radix + carry;
            *limb = value % 1_000_000_000;
            carry = value / 1_000_000_000;
        }
        if carry > 0 {
            limbs.push(carry);
        }
    }
    let mut out = limbs.pop().unwrap_or(0).to_string();
    for limb in limbs.iter().rev() {
        out.push_str(&format!("{limb:09}"));
    }
    if negative && out != "0" {
        out.insert(0, '-');
    }
    Ok(out)
}

/// Writes evidence against the assumptions in scope.
struct BodyEvidence<'a, 'db> {
    w: &'a Writer<'db>,
    givens: &'a [Pred<'db>],
    instance: Option<DefId<'db>>,
}

impl<'a, 'db> BodyEvidence<'a, 'db> {
    fn db(&self) -> &'db dyn Db {
        self.w.db()
    }

    fn given_index(&self, pred: Pred<'db>) -> Option<usize> {
        let db = self.db();
        self.givens
            .iter()
            .position(|given| *given == pred)
            .or_else(|| {
                self.givens
                    .iter()
                    .position(|given| preds_equal_up_to_comptime(db, *given, pred))
            })
    }

    fn super_index(&self, child: &LogicalEvidence<'db>, pred: Pred<'db>) -> R<usize> {
        let db = self.db();
        let head = match child {
            LogicalEvidence::Instance { instance, args, .. } => {
                let info = self
                    .w
                    .driver
                    .instances
                    .get(instance)
                    .ok_or("a superclass of an unindexed impl")?;
                TySubst::from_args(args.clone()).apply_pred(db, info.head)
            }
            LogicalEvidence::Builtin { pred }
            | LogicalEvidence::Superclass { pred, .. }
            | LogicalEvidence::Derived { pred, .. } => *pred,
        };
        let slots = hir_ty::solver::declared_superclass_predicates(db, head)
            .ok_or("a superclass without its trait declaration")?;
        if let Some(index) = slots.iter().position(|p| *p == pred) {
            return Ok(index);
        }
        let mut matches = slots
            .iter()
            .enumerate()
            .filter(|(_, p)| preds_equal_up_to_comptime(db, **p, pred));
        match (matches.next(), matches.next()) {
            (Some((index, _)), None) => Ok(index),
            _ => refuse("a superclass projection without a unique matching slot"),
        }
    }

    /// An impl method implicitly receives the superclasses of its own impl.
    /// The declaration already records their dictionaries in slot order.
    fn instance_assumption(&self, pred: Pred<'db>) -> R<SailJson> {
        let def = self
            .instance
            .ok_or("evidence that is an assumption from the impl's head")?;
        let db = self.db();
        let info = &self.w.driver.instances[&def];
        let args = (0..info.instance.type_var_elems(db).len())
            .map(|i| Ty::bound(db, i as u32))
            .collect::<Vec<_>>();
        let instance = o(vec![
            ("impl", s(self.w.def_name(def))),
            ("tyArgs", self.w.tys(&args)?),
            (
                "sub",
                a((0..info.preds.len())
                    .map(|i| o(vec![("given", n(i))]))
                    .collect()),
            ),
        ]);
        if pred == info.head {
            return Ok(instance);
        }
        let supers = hir_ty::solver::declared_superclass_predicates(db, info.head)
            .ok_or("a superclass without its trait declaration")?;
        let slot = supers
            .iter()
            .position(|p| *p == pred)
            .or_else(|| {
                supers
                    .iter()
                    .position(|p| preds_equal_up_to_comptime(db, *p, pred))
            })
            .ok_or("a dictionary outside the impl's assumptions")?;
        Ok(o(vec![(
            "super",
            o(vec![("of", instance), ("index", n(slot))]),
        )]))
    }

    fn evidence(&self, evidence: &LogicalEvidence<'db>) -> R<SailJson> {
        let db = self.db();
        match evidence {
            LogicalEvidence::Instance {
                instance,
                args,
                sub_evidence,
            } => Ok(o(vec![
                ("impl", s(self.w.def_name(*instance))),
                ("tyArgs", self.w.tys(args)?),
                ("sub", self.evidences(sub_evidence)?),
            ])),
            LogicalEvidence::Builtin { pred } => {
                if let Some(index) = self.given_index(*pred) {
                    return Ok(o(vec![("given", n(index))]));
                }
                match pred.kind(db) {
                    PredKind::InClass {
                        class: ClassId::Builtin(_),
                        ..
                    } => Ok(o(vec![("builtin", self.w.pred(*pred)?)])),
                    _ => self.instance_assumption(*pred),
                }
            }
            LogicalEvidence::Superclass { pred, child, .. } => Ok(o(vec![(
                "super",
                o(vec![
                    ("of", self.evidence(child)?),
                    ("index", n(self.super_index(child, *pred)?)),
                ]),
            )])),
            LogicalEvidence::Derived {
                kind,
                pred,
                sub_evidence,
            } => {
                if let DerivedClauseKind::Generic { adt } = kind
                    && let Some(proof) = self.w.generic_evidence(*adt, *pred)
                {
                    return proof;
                }
                if let Some(proof) = self
                    .w
                    .derived_storage_evidence(kind, *pred, || self.evidences(sub_evidence))
                {
                    return proof;
                }
                if let Some(proof) = self
                    .w
                    .derived_method_fields_evidence(kind, *pred, || self.evidences(sub_evidence))
                {
                    return proof;
                }
                Ok(o(vec![
                    ("derived", s(derived_kind(kind))),
                    ("pred", self.w.pred(*pred)?),
                    ("sub", self.evidences(sub_evidence)?),
                ]))
            }
        }
    }

    fn evidences(&self, evidence: &[LogicalEvidence<'db>]) -> R<SailJson> {
        Ok(a(evidence
            .iter()
            .map(|evidence| self.evidence(evidence))
            .collect::<R<Vec<_>>>()?))
    }
}

impl<'a, 'db> BodyWriter<'a, 'db> {
    fn db(&self) -> &'db dyn Db {
        self.w.db()
    }

    fn local(&mut self, key: LocalKey<'db>) -> usize {
        let next = self.locals.len();
        *self.locals.entry(key).or_insert(next)
    }

    fn view(&self) -> BodyDesugarView<'_, 'db> {
        BodyDesugarView::new(self.pre)
    }

    fn resolution(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> Option<hir_nameres::Resolution<'db>> {
        self.index.expr_resolutions.get(&(body, expr)).cloned()
    }

    fn sem_ty(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> R<Ty<'db>> {
        match self.index.expr_tys.get(&(body, expr)) {
            Some(ty) => Ok(*ty),
            None => refuse("an expression without a type"),
        }
    }

    // Annotated locals can retain aliases inside memory or storage. Select the
    // collection operation and instantiate its helper at the expanded type.
    fn collection_ty(&self, ty: Ty<'db>) -> Ty<'db> {
        let module = self.info.module;
        self.w.driver.try_module_resolution(module).map_or(ty, |r| {
            AliasNormalizer::new(self.db(), module, &r.item_resolutions).normalize_ty(ty)
        })
    }

    fn evidence(&self, evidence: &LogicalEvidence<'db>) -> R<SailJson> {
        BodyEvidence {
            w: self.w,
            givens: &self.givens,
            instance: match self.info.kind {
                FunctionInfoKind::InstanceMethod { instance, .. } => Some(instance),
                _ => None,
            },
        }
        .evidence(evidence)
    }

    /// A literal's evidence, when it is not the builtin trait's at a builtin
    /// type: there the literal is the value.
    fn literal_via(&self, evidence: Option<&LogicalEvidence<'db>>) -> R<Option<SailJson>> {
        let db = self.db();
        match evidence {
            None => Ok(None),
            Some(LogicalEvidence::Builtin { pred })
                if matches!(
                    pred.kind(db),
                    PredKind::InClass {
                        class: ClassId::Builtin(_),
                        main,
                        ..
                    } if matches!(
                        strip_comptime_ty(db, *main).kind(db),
                        TyKind::Named {
                            ctor: TyCtor::Builtin(_),
                            ..
                        }
                    )
                ) =>
            {
                Ok(None)
            }
            Some(evidence) => Ok(Some(self.evidence(evidence)?)),
        }
    }

    /// The evidence solved for a call, in the order of the callee's
    /// assumptions.
    fn call_site(
        &self,
        body: FuncBody<'db>,
        call: Id<Expr<'db>>,
        callee: Id<Expr<'db>>,
    ) -> Vec<(Pred<'db>, LogicalEvidence<'db>)> {
        let mut found = self
            .index
            .call_evidence
            .get(&(body, call, callee))
            .map(|found| found.iter().collect::<Vec<_>>())
            .unwrap_or_default();
        found.sort_by_key(|evidence| evidence.obligation);
        found.dedup_by_key(|evidence| evidence.obligation);
        found
            .into_iter()
            .filter_map(|evidence| {
                Some((
                    self.result.obligations.get(evidence.obligation)?.pred,
                    evidence.evidence.clone(),
                ))
            })
            .collect()
    }

    /// A function as a callee or a value, with the evidence `found` for it.
    fn function_ref(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        def: DefId<'db>,
        found: &[(Pred<'db>, LogicalEvidence<'db>)],
    ) -> R<SailJson> {
        let db = self.db();
        let scheme = module_id_for_source_file(db, def.file(db))
            .and_then(|module| hir_ty::function_scheme(db, module, def))
            .ok_or("a use of a function without a type scheme")?;
        let wanted = scheme
            .body(db)
            .preds(db)
            .iter()
            .filter(|pred| matches!(pred.kind(db), PredKind::InClass { .. }))
            .count();
        if wanted != found.len() {
            return refuse("a use of a function without evidence for each of its assumptions");
        }
        let type_args = if scheme.binder_count(db) == 0 {
            &[][..]
        } else {
            self.result
                .function_instantiations
                .iter()
                .find(|site| site.body == body && site.expr == expr && site.function == def)
                .ok_or("a function reference without its inferred type arguments")?
                .type_args
                .as_slice()
        };
        // A generated constructor call can leave an inherited phantom parameter
        // unconstrained by its operands. The caller and callee share this binder.
        let mut args = type_args.to_vec();
        if let Some(callee) = self.w.driver.functions.get(&def) {
            for (arg, var) in args.iter_mut().zip(&callee.type_vars) {
                if matches!(arg.kind(db), TyKind::Unknown)
                    && var.owner.kind(db) == DefKind::Contract
                    && let Some(binder) = self.info.type_vars.iter().position(|v| v == var)
                {
                    *arg = Ty::bound(db, binder as u32);
                }
            }
        }
        let evidence = found
            .iter()
            .map(|(_, evidence)| self.evidence(evidence))
            .collect::<R<Vec<_>>>()?;
        self.w.instantiated_function(def, scheme, &args, evidence)
    }

    /// A trait's method as a callee or a value: the first evidence found is
    /// the trait's, the rest are for the method's own assumptions.
    fn method_ref(
        &self,
        class: Option<DefId<'db>>,
        method: &str,
        found: &[(Pred<'db>, LogicalEvidence<'db>)],
        ty: SailJson,
    ) -> R<SailJson> {
        let db = self.db();
        let Some(((pred, dictionary), own)) = found.split_first() else {
            return refuse("a use of a method without evidence");
        };
        let PredKind::InClass {
            class: ClassId::User(found_class),
            ..
        } = pred.kind(db)
        else {
            return refuse("a use of a method whose evidence is not a trait's");
        };
        if class.is_some_and(|class| class != *found_class) {
            return refuse("a use of a method whose first evidence is another trait's");
        }
        let own = own
            .iter()
            .map(|(_, evidence)| self.evidence(evidence))
            .collect::<R<Vec<_>>>()?;
        Ok(node(
            "method",
            vec![
                ("trait", s(self.w.def_name(*found_class))),
                ("method", s(method)),
                ("evidence", self.evidence(dictionary)?),
                ("own", a(own)),
                ("ty", ty),
            ],
        ))
    }

    fn fn_ty(&self, params: Vec<Ty<'db>>, ret: Ty<'db>) -> R<SailJson> {
        self.w.ty(Ty::function(self.db(), params, ret))
    }

    fn lookup_operator_function(&self, name: &str) -> Option<hir_nameres::Resolution<'db>> {
        let db = self.db();
        let file = self.info.module.def_id_value(db).file(db);
        if let Some(module_id) = module_id_for_source_file(db, file) {
            let env = nameres::module_env(db, module_id);
            let local = env
                .item_scope
                .as_ref()
                .and_then(|scope| scope.term_resolution(name));
            return local.or_else(|| env.terms.get(name).cloned());
        }
        hir_nameres::item_scope(db, self.info.module).term_resolution(name)
    }

    /// A call of the function an operator stands for.
    fn operator_function(
        &self,
        name: &str,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        callee_ty: SailJson,
    ) -> R<SailJson> {
        match self.lookup_operator_function(name) {
            Some(hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Function,
            }) => self.function_ref(body, expr, def, &self.call_site(body, expr, expr)),
            Some(hir_nameres::Resolution::Builtin(kind)) => Ok(node(
                "builtin",
                vec![("name", s(builtin_name(kind))), ("ty", callee_ty)],
            )),
            _ => refuse(format!("the operator function {name}, not found")),
        }
    }

    fn local_ref(&mut self, key: LocalKey<'db>, name: &str, ty: SailJson) -> SailJson {
        node(
            "local",
            vec![("local", n(self.local(key))), ("name", s(name)), ("ty", ty)],
        )
    }

    /// The node a name stands for, when it is a local or a parameter.
    fn binding(
        &mut self,
        resolution: &hir_nameres::Resolution<'db>,
        name: &str,
        ty: SailJson,
    ) -> Option<SailJson> {
        match resolution {
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt }) => {
                Some(self.local_ref(LocalKey::Let(*body, *stmt), name, ty))
            }
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern { body, pat }) => {
                Some(self.local_ref(LocalKey::Pat(*body, *pat), name, ty))
            }
            hir_nameres::Resolution::Param(param) if param.body == self.root => Some(node(
                "param",
                vec![
                    ("index", n(param.index.as_u32() as usize)),
                    ("name", s(name)),
                    ("ty", ty),
                ],
            )),
            hir_nameres::Resolution::Param(param) => {
                Some(self.local_ref(LocalKey::Param(param.body, param.index.as_u32()), name, ty))
            }
            _ => None,
        }
    }

    fn ctor_ref(&self, adt: DefId<'db>, index: hir_nameres::CtorIndex, ty: SailJson) -> SailJson {
        let db = self.db();
        let name = self
            .w
            .driver
            .adts
            .get(&adt)
            .and_then(|info| info.adt.ctors(db).get(index.as_usize()))
            .map(|ctor| ident_text(db, &ctor.name))
            .unwrap_or_default();
        node(
            "ctor",
            vec![
                ("adt", s(self.w.def_name(adt))),
                ("index", n(index.as_usize())),
                ("name", s(name)),
                ("ty", ty),
            ],
        )
    }

    fn ctor_arity(&self, adt: DefId<'db>, index: hir_nameres::CtorIndex) -> Option<usize> {
        let db = self.db();
        self.w
            .driver
            .adts
            .get(&adt)
            .and_then(|info| info.adt.ctors(db).get(index.as_usize()))
            .map(|ctor| ctor.field_count)
    }

    /// A name used as a value.
    fn value(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        resolution: Option<hir_nameres::Resolution<'db>>,
        name: &str,
        sem_ty: Ty<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let ty = self.w.ty(sem_ty)?;
        let Some(resolution) = resolution else {
            return refuse("a name that is not resolved");
        };
        if let Some(binding) = self.binding(&resolution, name, ty.clone()) {
            return Ok(binding);
        }
        match resolution {
            hir_nameres::Resolution::Ctor { ty: adt, index } => Ok(self.ctor_ref(adt, index, ty)),
            hir_nameres::Resolution::Builtin(hir_nameres::BuiltinKind::Constructor(ctor)) => {
                Ok(node(
                    "builtinCtor",
                    vec![("name", s(builtin_ctor(ctor))), ("ty", ty)],
                ))
            }
            hir_nameres::Resolution::Builtin(
                kind @ (hir_nameres::BuiltinKind::Function(_)
                | hir_nameres::BuiltinKind::ClassMethod(_)),
            ) => Ok(node(
                "builtin",
                vec![("name", s(builtin_name(kind))), ("ty", ty)],
            )),
            hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Function,
            } => {
                let found = self
                    .index
                    .function_value_evidence
                    .get(&(body, id, def))
                    .cloned()
                    .unwrap_or_default();
                self.function_ref(body, id, def, &found)
            }
            hir_nameres::Resolution::ClassMethod { class, name } => {
                let found = self
                    .index
                    .class_method_value_bindings
                    .get(&(body, id))
                    .cloned()
                    .unwrap_or_default();
                self.method_ref(Some(class), &name, &found, ty)
            }
            hir_nameres::Resolution::Field(field) => {
                if self.w.legacy_storage {
                    let (name, read) = self.legacy_field_call(field, None)?;
                    return Ok(node(
                        "sugar",
                        vec![
                            ("form", o(vec![("fieldRead", s(name))])),
                            ("means", read),
                            ("ty", ty),
                        ],
                    ));
                }
                let (place, place_ty, field_name) = self.field_ref(field)?;
                // A storage array's field is its handle: it is not loaded.
                let means = if ty_is_storage_array(db, place_ty) && place_ty == sem_ty {
                    place
                } else {
                    let load_ty = Ty::function(db, vec![place_ty], sem_ty);
                    let callee = self.field_method("CanStore", "load", load_ty)?;
                    node(
                        "call",
                        vec![
                            ("callee", callee),
                            ("args", a(vec![place])),
                            ("ty", ty.clone()),
                        ],
                    )
                };
                Ok(node(
                    "sugar",
                    vec![
                        ("form", o(vec![("fieldRead", s(field_name))])),
                        ("means", means),
                        ("ty", ty),
                    ],
                ))
            }
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::TypeVar(_)) => {
                refuse("a type variable as a value")
            }
            hir_nameres::Resolution::Def { .. } => refuse("a definition as a value"),
            hir_nameres::Resolution::Module(_) => refuse("a module as a value"),
            hir_nameres::Resolution::DotCtorDeferred => refuse("a constructor not chosen"),
            hir_nameres::Resolution::Builtin(_) => refuse("a builtin type or trait as a value"),
            hir_nameres::Resolution::MethodDeferred { .. } => refuse("a method not chosen"),
            hir_nameres::Resolution::Err => refuse("a name that is not resolved"),
            hir_nameres::Resolution::Local(_) | hir_nameres::Resolution::Param(_) => {
                refuse("a local that is not bound")
            }
        }
    }

    /// A call of the generated function that returns a field's place, with
    /// the place's type and the field's name.
    fn field_ref(&self, field: hir_nameres::FieldId<'db>) -> R<(SailJson, Ty<'db>, String)> {
        let db = self.db();
        let (module, contract) = self.w.contract_of(field.contract)?;
        let tys = self.w.field_tys(module, contract)?;
        let index = field.index.as_usize();
        let Some(field_ty) = tys.get(index) else {
            return refuse("a field that its contract does not have");
        };
        let (_, place_ty) = self.w.std_adt_ty("storage", vec![*field_ty])?;
        let name = ident_text(db, contract.fields(db)[index].name());
        let place = node(
            "call",
            vec![
                (
                    "callee",
                    node(
                        "fn",
                        vec![
                            ("name", s(self.w.field_ref_name(contract, index))),
                            ("tyArgs", a(vec![])),
                            ("evidence", a(vec![])),
                            ("ty", self.fn_ty(vec![], place_ty)?),
                        ],
                    ),
                ),
                ("args", a(vec![])),
                ("ty", self.w.ty(place_ty)?),
            ],
        );
        Ok((place, place_ty, name))
    }

    /// The method of std's trait `class` that a read or a write of a field
    /// stands for, with the evidence solved where it is written.
    fn field_method(&self, class: &str, method: &str, callee_ty: Ty<'db>) -> R<SailJson> {
        let class = self.w.std_class(class)?;
        let pred = self.w.method_pred(class, method, callee_ty)?;
        let evidence = self.w.solve(self.env, pred)?;
        Ok(node(
            "method",
            vec![
                ("trait", s(self.w.def_name(class))),
                ("method", s(method)),
                ("evidence", self.evidence(&evidence)?),
                ("own", a(vec![])),
                ("ty", self.w.ty(callee_ty)?),
            ],
        ))
    }

    /// Whether `expr` is a place in storage that an index is taken of, as the
    /// specializer decides it.
    fn is_storage_index_expr(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> bool {
        let db = self.db();
        if self
            .index
            .expr_tys
            .get(&(body, expr))
            .is_some_and(|ty| ty_is_storage_collection(db, self.collection_ty(*ty)))
        {
            return true;
        }
        if matches!(
            self.resolution(body, expr),
            Some(hir_nameres::Resolution::Field(_))
        ) {
            return true;
        }
        match &body.exprs(db).get(expr).kind {
            ExprKind::Index { base, .. } => self.is_storage_index_expr(body, *base),
            ExprKind::TypeAnnot { expr, .. } => self.is_storage_index_expr(body, *expr),
            _ => false,
        }
    }

    /// The place of a collection in storage: a contract's field, an element
    /// that is itself a collection, or a value that holds such a place.
    fn collection_place(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> R<(SailJson, Ty<'db>)> {
        let db = self.db();
        if let Some(hir_nameres::Resolution::Field(field)) = self.resolution(body, expr) {
            let (place, place_ty, _) = self.field_ref(field)?;
            return Ok((place, place_ty));
        }
        match &body.exprs(db).get(expr).kind {
            ExprKind::Index { base, .. } if self.is_storage_index_expr(body, *base) => {
                self.storage_index_place(body, expr)
            }
            ExprKind::TypeAnnot { expr: inner, .. } => self.collection_place(body, *inner),
            _ => Ok((
                self.expr(body, expr)?,
                self.collection_ty(self.sem_ty(body, expr)?),
            )),
        }
    }

    /// Instantiate a synthetic reference, which has no callee expression in HIR.
    fn synthetic_std_function(&self, name: &str, callee_ty: Ty<'db>) -> R<SailJson> {
        let db = self.db();
        let Some(def) = self
            .w
            .driver
            .functions
            .keys()
            .copied()
            .find(|def| is_canonical_std_def_named(db, *def, name))
        else {
            return refuse(format!("std's function {name}, not reachable"));
        };
        let Some(scheme) = module_id_for_source_file(db, def.file(db))
            .and_then(|module| hir_ty::function_scheme(db, module, def))
        else {
            return refuse(format!("std's function {name}, without a type"));
        };
        let mut subst = TySubst::default();
        if !subst.match_ty(db, scheme.body(db).ty(db), callee_ty) {
            return refuse(format!(
                "std's function {name} at a type that is not its own"
            ));
        }
        let evidence = scheme
            .body(db)
            .preds(db)
            .iter()
            .filter(|pred| matches!(pred.kind(db), PredKind::InClass { .. }))
            .map(|pred| {
                let goal = subst.apply_pred(db, *pred);
                // An implicit std helper first uses the caller's dictionaries.
                // Its own module supplies otherwise invisible standard impls.
                let env = if pred_is_closed(db, goal)
                    && matches!(
                        solve(db, self.env, canonical_goal(db, goal)),
                        Solution::NoSolution
                    ) {
                    self.w
                        .driver
                        .try_module_trait_env(self.w.driver.functions[&def].module)
                        .ok_or("a module without a trait environment")?
                } else {
                    self.env
                };
                self.evidence(&self.w.solve(env, goal)?)
            })
            .collect::<R<Vec<_>>>()?;
        self.w
            .instantiated_function(def, scheme, &subst.specialization_args(), evidence)
    }

    /// The place `base[index]` stands for when `base` is a collection in
    /// storage: std's `lidx(base, index)`, the `LValueIdxAccess` of the
    /// collection. For a mapping the compiled code computes the same slot
    /// with its own helper.
    fn storage_index_place(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> R<(SailJson, Ty<'db>)> {
        let db = self.db();
        let target = body.exprs(db).get(expr);
        let ExprKind::Index { base, index } = &target.kind else {
            return refuse("an index");
        };
        // The read a compound assignment makes of its own target.
        if let Some((_, ty, place)) = self
            .places
            .iter()
            .rev()
            .find(|(span, _, _)| *span == target.span)
        {
            return Ok((place.clone(), *ty));
        }
        let (collection, collection_ty) = self.collection_place(body, *base)?;
        let Some(place_ty) = storage_collection_element_ref_ty(db, collection_ty) else {
            return refuse("an index of a place in storage that is not a collection");
        };
        let index_ty = self.sem_ty(body, *index)?;
        let index = self.expr(body, *index)?;
        let callee_ty = Ty::function(db, vec![collection_ty, index_ty], place_ty);
        let place = node(
            "call",
            vec![
                ("callee", self.synthetic_std_function("lidx", callee_ty)?),
                ("args", a(vec![collection, index])),
                ("ty", self.w.ty(place_ty)?),
            ],
        );
        Ok((place, place_ty))
    }

    /// `base[index] = value` at a collection in storage: the place is taken
    /// once and kept, then `CanWrite.write` writes to it. The parser writes
    /// `base[index] op= value` as `base[index] = base[index] op value`, and
    /// that read is of the kept place.
    fn storage_index_store(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> R<SailJson> {
        let db = self.db();
        let (place, place_ty) = self.storage_index_place(body, lhs)?;
        let kept = self.local(LocalKey::Place(body, lhs));
        let kept_ty = self.w.ty(place_ty)?;
        let kept_ref = node(
            "local",
            vec![
                ("local", n(kept)),
                ("name", s("$place")),
                ("ty", kept_ty.clone()),
            ],
        );
        self.places
            .push((body.exprs(db).get(lhs).span, place_ty, kept_ref.clone()));
        let value = self.expr(body, rhs);
        self.places.pop();
        let value = value?;
        let unit = Ty::unit(db);
        let store_ty = Ty::function(db, vec![place_ty, self.sem_ty(body, rhs)?], unit);
        let callee = self.field_method("CanWrite", "write", store_ty)?;
        let store = node(
            "call",
            vec![
                ("callee", callee),
                ("args", a(vec![kept_ref, value])),
                ("ty", self.w.ty(unit)?),
            ],
        );
        let kept = node(
            "let",
            vec![
                ("local", n(kept)),
                ("name", s("$place")),
                ("ty", kept_ty),
                ("init", place),
                ("comptime", SailJson::Bool(false)),
            ],
        );
        let block = node(
            "block",
            vec![("body", a(vec![kept, node("expr", vec![("e", store)])]))],
        );
        Ok(node(
            "sugar",
            vec![
                ("form", o(vec![("index", s("write"))])),
                ("means", a(vec![block])),
            ],
        ))
    }

    /// The implicit first argument of a call written `receiver.method(…)`.
    fn ufcs_receiver(
        &self,
        body: FuncBody<'db>,
        callee: Id<Expr<'db>>,
        resolution: Option<&hir_nameres::Resolution<'db>>,
    ) -> Option<Id<Expr<'db>>> {
        let db = self.db();
        if !matches!(
            resolution,
            Some(hir_nameres::Resolution::ClassMethod { .. })
        ) {
            return None;
        }
        let ExprKind::Field { base, .. } = &body.exprs(db).get(callee).kind else {
            return None;
        };
        if !matches!(&body.exprs(db).get(*base).kind, ExprKind::Ident(_)) {
            return Some(*base);
        }
        matches!(
            self.resolution(body, *base),
            Some(hir_nameres::Resolution::Field(_))
                | Some(hir_nameres::Resolution::Param(_))
                | Some(hir_nameres::Resolution::Local(
                    hir_nameres::LocalBinding::Let { .. }
                        | hir_nameres::LocalBinding::Pattern { .. }
                ))
        )
        .then_some(*base)
    }

    fn call(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        callee: Id<Expr<'db>>,
        args: &[Id<Expr<'db>>],
        ty: SailJson,
    ) -> R<SailJson> {
        let db = self.db();
        let conversion = self
            .index
            .string_coercion_evidence
            .get(&(body, id))
            .and_then(|proof| {
                let source = self
                    .w
                    .std_adt_ty("string", vec![])
                    .map_or_else(|_| Ty::string(db), |(_, ty)| ty);
                let identity = LogicalEvidence::Builtin {
                    pred: Pred::in_class(
                        db,
                        ClassId::Builtin(BuiltinClassId::Str),
                        source,
                        Vec::new(),
                    ),
                };
                (proof != &identity).then(|| (source, proof.clone()))
            });
        let resolution = self.resolution(body, callee);
        let arg_ids = self
            .ufcs_receiver(body, callee, resolution.as_ref())
            .into_iter()
            .chain(args.iter().copied())
            .collect::<Vec<_>>();
        let args = arg_ids
            .iter()
            .map(|arg| self.expr(body, *arg))
            .collect::<R<Vec<_>>>()?;
        let callee_ty = match self.index.expr_tys.get(&(body, callee)) {
            Some(ty) if matches!(ty.kind(db), TyKind::Function { .. }) => self.w.ty(*ty)?,
            _ => {
                let params = arg_ids
                    .iter()
                    .map(|arg| self.sem_ty(body, *arg))
                    .collect::<R<Vec<_>>>()?;
                self.fn_ty(params, self.sem_ty(body, id)?)?
            }
        };
        let found = self.call_site(body, id, callee);
        let mut invoke = None;
        let callee_node = match resolution {
            Some(hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Function,
            }) => self.function_ref(body, callee, def, &found)?,
            Some(hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Adt,
            }) => self.ctor_ref(def, hir_nameres::CtorIndex::from_usize(0), callee_ty),
            Some(hir_nameres::Resolution::Ctor { ty: adt, index }) => {
                self.ctor_ref(adt, index, callee_ty)
            }
            Some(hir_nameres::Resolution::ClassMethod { class, name }) => {
                self.method_ref(Some(class), &name, &found, callee_ty)?
            }
            Some(hir_nameres::Resolution::Builtin(kind)) => match kind {
                hir_nameres::BuiltinKind::Constructor(ctor) => node(
                    "builtinCtor",
                    vec![("name", s(builtin_ctor(ctor))), ("ty", callee_ty)],
                ),
                hir_nameres::BuiltinKind::Function(_) => node(
                    "builtin",
                    vec![("name", s(builtin_name(kind))), ("ty", callee_ty)],
                ),
                hir_nameres::BuiltinKind::ClassMethod(_) => {
                    let mut members = vec![("name", s(builtin_name(kind)))];
                    if let Some((_, evidence)) = found.first() {
                        members.push(("evidence", self.evidence(evidence)?));
                    }
                    members.push(("ty", callee_ty));
                    node("builtin", members)
                }
                hir_nameres::BuiltinKind::Type(_) | hir_nameres::BuiltinKind::Class(_) => {
                    return refuse("a call of a builtin type or trait");
                }
            },
            Some(hir_nameres::Resolution::Field(_)) => {
                return refuse("a call of a contract's field");
            }
            Some(
                hir_nameres::Resolution::Local(
                    hir_nameres::LocalBinding::Let { .. }
                    | hir_nameres::LocalBinding::Pattern { .. },
                )
                | hir_nameres::Resolution::Param(_),
            ) => {
                if let Some((_, evidence)) = found.first() {
                    invoke = Some(self.evidence(evidence)?);
                }
                // A name in callee position has no type of its own on record.
                let named = match (&body.exprs(db).get(callee).kind, resolution.as_ref()) {
                    (ExprKind::Ident(name), Some(resolution)) => {
                        self.binding(resolution, &ident_text(db, name), callee_ty.clone())
                    }
                    _ => None,
                };
                match named {
                    Some(named) => named,
                    None => self.expr(body, callee)?,
                }
            }
            None if !matches!(
                &body.exprs(db).get(callee).kind,
                ExprKind::Ident(_) | ExprKind::Field { .. }
            ) =>
            {
                if let Some((_, evidence)) = found.first() {
                    invoke = Some(self.evidence(evidence)?);
                }
                self.expr(body, callee)?
            }
            _ => return refuse("a call whose callee is not resolved"),
        };
        let mut members = vec![("callee", callee_node), ("args", a(args))];
        if let Some(invoke) = invoke {
            members.push(("invoke", invoke));
        }
        if let Some((source, proof)) = conversion {
            let ret = self.sem_ty(body, id)?;
            members.push(("ty", self.w.ty(source)?));
            let callee = node(
                "builtin",
                vec![
                    ("name", s("Str.fromString")),
                    ("evidence", self.evidence(&proof)?),
                    ("ty", self.fn_ty(vec![source], ret)?),
                ],
            );
            return Ok(node(
                "call",
                vec![
                    ("callee", callee),
                    ("args", a(vec![node("call", members)])),
                    ("ty", ty),
                ],
            ));
        }
        members.push(("ty", ty));
        Ok(node("call", members))
    }

    fn pair(
        &self,
        head: SailJson,
        head_ty: Ty<'db>,
        tail: SailJson,
        tail_ty: Ty<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let pair_ty = Ty::named(
            db,
            TyCtor::Builtin(BuiltinTyCtor::Pair),
            vec![head_ty, tail_ty],
        );
        Ok(node(
            "call",
            vec![
                (
                    "callee",
                    node(
                        "builtinCtor",
                        vec![
                            ("name", s("pair")),
                            ("ty", self.fn_ty(vec![head_ty, tail_ty], pair_ty)?),
                        ],
                    ),
                ),
                ("args", a(vec![head, tail])),
                ("ty", self.w.ty(pair_ty)?),
            ],
        ))
    }

    /// A tuple as nested pairs, with its type.
    fn tuple(&mut self, body: FuncBody<'db>, elems: &[Id<Expr<'db>>]) -> R<(SailJson, Ty<'db>)> {
        let db = self.db();
        match elems.split_first() {
            None => Ok((
                node(
                    "builtinCtor",
                    vec![("name", s("unit")), ("ty", self.w.ty(Ty::unit(db))?)],
                ),
                Ty::unit(db),
            )),
            Some((head, [])) => Ok((self.expr(body, *head)?, self.sem_ty(body, *head)?)),
            Some((head, tail)) => {
                let head_ty = self.sem_ty(body, *head)?;
                let head = self.expr(body, *head)?;
                let (tail, tail_ty) = self.tuple(body, tail)?;
                let pair_ty = Ty::named(
                    db,
                    TyCtor::Builtin(BuiltinTyCtor::Pair),
                    vec![head_ty, tail_ty],
                );
                Ok((self.pair(head, head_ty, tail, tail_ty)?, pair_ty))
            }
        }
    }

    fn struct_field(
        &self,
        body: FuncBody<'db>,
        base: Id<Expr<'db>>,
        field: &SpannedElem<'db, Ident<'db>>,
    ) -> Option<(DefId<'db>, usize)> {
        let db = self.db();
        // A staged struct value is projected like its value.
        let ty = strip_comptime_ty(db, *self.index.expr_tys.get(&(body, base))?);
        let TyKind::Named {
            ctor: TyCtor::User(user),
            ..
        } = ty.kind(db)
        else {
            return None;
        };
        // Only a struct is lowered to one constructor with named fields.
        let [ctor] = self.w.driver.adts.get(&user.def)?.adt.ctors(db).as_slice() else {
            return None;
        };
        let index = ctor
            .field_names
            .as_ref()?
            .iter()
            .position(|name| name.atom() == field.atom())?;
        Some((user.def, index))
    }

    fn expr(&mut self, body: FuncBody<'db>, id: Id<Expr<'db>>) -> R<SailJson> {
        let db = self.db();
        if let Some(read) = self.compound_reads.get(&(body, id)) {
            return Ok(read.clone());
        }
        let expr = body.exprs(db).get(id);
        let sem_ty = self.sem_ty(body, id)?;
        let ty = self.w.ty(sem_ty)?;
        if let Some(old) = self.saved_member_leaf(body, id, &ty) {
            return Ok(old);
        }
        let resolution = self.resolution(body, id);
        match &expr.kind {
            ExprKind::Lit(LitKind::Number(text) | LitKind::Hex(text)) => {
                let mut members = vec![("int", s(decimal(text)?))];
                if let Some(via) =
                    self.literal_via(self.index.integer_literal_evidence.get(&(body, id)))?
                {
                    members.push(("via", via));
                }
                members.push(("ty", ty));
                Ok(node("lit", members))
            }
            ExprKind::Lit(LitKind::String(text)) => {
                let mut members = vec![("value", s(string_value(text)?))];
                if let Some(via) =
                    self.literal_via(self.index.string_coercion_evidence.get(&(body, id)))?
                {
                    members.push(("via", via));
                }
                members.push(("ty", ty));
                Ok(node("str", members))
            }
            ExprKind::Lit(LitKind::Error) | ExprKind::Error => refuse("a form that did not parse"),
            ExprKind::Ident(name) => {
                self.value(body, id, resolution, &ident_text(db, name), sem_ty)
            }
            ExprKind::Call { callee, args } => self.call(body, id, *callee, args, ty),
            ExprKind::DotCtor { args, .. } => {
                let callee_ty = |this: &Self| -> R<SailJson> {
                    let params = args
                        .iter()
                        .map(|arg| this.sem_ty(body, *arg))
                        .collect::<R<Vec<_>>>()?;
                    this.fn_ty(params, sem_ty)
                };
                let (ctor, arity) = match resolution {
                    Some(hir_nameres::Resolution::Ctor { ty: adt, index }) => {
                        let arity = self.ctor_arity(adt, index);
                        if arity == Some(0) && args.is_empty() {
                            return Ok(self.ctor_ref(adt, index, ty));
                        }
                        (self.ctor_ref(adt, index, callee_ty(self)?), arity)
                    }
                    Some(hir_nameres::Resolution::Builtin(
                        hir_nameres::BuiltinKind::Constructor(ctor),
                    )) => {
                        if args.is_empty() {
                            return Ok(node(
                                "builtinCtor",
                                vec![("name", s(builtin_ctor(ctor))), ("ty", ty)],
                            ));
                        }
                        (
                            node(
                                "builtinCtor",
                                vec![("name", s(builtin_ctor(ctor))), ("ty", callee_ty(self)?)],
                            ),
                            None,
                        )
                    }
                    _ => return refuse("a constructor not chosen"),
                };
                if arity.is_some_and(|arity| arity != args.len()) {
                    return refuse("a constructor used without all of its fields");
                }
                let args = args
                    .iter()
                    .map(|arg| self.expr(body, *arg))
                    .collect::<R<Vec<_>>>()?;
                Ok(node(
                    "call",
                    vec![("callee", ctor), ("args", a(args)), ("ty", ty)],
                ))
            }
            ExprKind::BinOp { lhs, op, rhs } => {
                let op = *op.atom();
                let lhs_ty = self.sem_ty(body, *lhs)?;
                let rhs_ty = self.sem_ty(body, *rhs)?;
                let left = self.expr(body, *lhs)?;
                let right = self.expr(body, *rhs)?;
                let bool_lit = |this: &Self, value: &str| -> R<SailJson> {
                    Ok(node(
                        "builtinCtor",
                        vec![("name", s(value)), ("ty", this.w.ty(Ty::bool(db))?)],
                    ))
                };
                let means = match op {
                    BinOp::And => node(
                        "if",
                        vec![
                            ("cond", left),
                            ("then", right),
                            ("else", bool_lit(self, "false")?),
                            ("ty", ty.clone()),
                        ],
                    ),
                    BinOp::Or => node(
                        "if",
                        vec![
                            ("cond", left),
                            ("then", bool_lit(self, "true")?),
                            ("else", right),
                            ("ty", ty.clone()),
                        ],
                    ),
                    _ => {
                        let callee_ty = self.fn_ty(vec![lhs_ty, rhs_ty], sem_ty)?;
                        let callee = if let Some((_, method)) = overloaded_operator_method(op) {
                            self.method_ref(None, method, &self.call_site(body, id, id), callee_ty)?
                        } else if let Some(name) = plain_operator_function(op) {
                            self.operator_function(name, body, id, callee_ty)?
                        } else {
                            return refuse("an operator that did not parse");
                        };
                        node(
                            "call",
                            vec![
                                ("callee", callee),
                                ("args", a(vec![left, right])),
                                ("ty", ty.clone()),
                            ],
                        )
                    }
                };
                Ok(node(
                    "sugar",
                    vec![
                        ("form", o(vec![("binop", s(bin_op_text(op)))])),
                        ("means", means),
                        ("ty", ty),
                    ],
                ))
            }
            ExprKind::UnaryOp { op, expr: operand } => {
                let op = *op.atom();
                let operand_ty = self.sem_ty(body, *operand)?;
                let arg = self.expr(body, *operand)?;
                let callee_ty = self.fn_ty(vec![operand_ty], sem_ty)?;
                let (text, callee) = match op {
                    UnOp::Not => ("!", self.operator_function("not", body, id, callee_ty)?),
                    UnOp::BitNot => (
                        "~",
                        self.method_ref(None, "bnot", &self.call_site(body, id, id), callee_ty)?,
                    ),
                    UnOp::Error => return refuse("an operator that did not parse"),
                };
                Ok(node(
                    "sugar",
                    vec![
                        ("form", o(vec![("unop", s(text))])),
                        (
                            "means",
                            node(
                                "call",
                                vec![
                                    ("callee", callee),
                                    ("args", a(vec![arg])),
                                    ("ty", ty.clone()),
                                ],
                            ),
                        ),
                        ("ty", ty),
                    ],
                ))
            }
            ExprKind::Tuple(elems) => Ok(self.tuple(body, elems)?.0),
            ExprKind::TypeAnnot { expr: inner, .. } => Ok(node(
                "annot",
                vec![("e", self.expr(body, *inner)?), ("ty", ty)],
            )),
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let (cond, then_expr, else_expr) = self
                    .view()
                    .if_expr_match(body, id)
                    .map(|view| (view.cond, view.then_expr, view.else_expr))
                    .unwrap_or((*cond, *then_expr, *else_expr));
                Ok(node(
                    "if",
                    vec![
                        ("cond", self.expr(body, cond)?),
                        ("then", self.expr(body, then_expr)?),
                        ("else", self.expr(body, else_expr)?),
                        ("ty", ty),
                    ],
                ))
            }
            ExprKind::Proxy { .. } => {
                let TyKind::Named {
                    ctor: TyCtor::User(user),
                    ..
                } = sem_ty.kind(db)
                else {
                    return refuse("a proxy whose type is not a type of the program");
                };
                let Some(index) = self.w.driver.adts.get(&user.def).and_then(|info| {
                    info.adt
                        .ctors(db)
                        .iter()
                        .position(|ctor| ident_text(db, &ctor.name) == "Proxy")
                }) else {
                    return refuse("a proxy whose type has no constructor Proxy");
                };
                Ok(self.w.ctor_node(user.def, index, ty))
            }
            ExprKind::Lambda {
                params,
                body: lambda,
                ..
            } => {
                let signature = match sem_ty.kind(db) {
                    TyKind::Named {
                        ctor: TyCtor::User(user),
                        ..
                    } => self.w.closure_tys.get(&user.def).copied().unwrap_or(sem_ty),
                    _ => sem_ty,
                };
                let TyKind::Function {
                    params: param_tys,
                    ret,
                } = signature.kind(db)
                else {
                    return refuse("a lambda whose type is not a function's");
                };
                if param_tys.len() != params.atom().len() {
                    return refuse("a lambda whose parameters are not its type's");
                }
                let names = param_names(db, params.atom());
                let mut written = Vec::new();
                for (index, (name, param_ty)) in names.iter().zip(param_tys).enumerate() {
                    let local = self.local(LocalKey::Param(*lambda, index as u32));
                    written.push(o(vec![
                        ("local", n(local)),
                        ("name", s(name)),
                        ("ty", self.w.ty(*param_ty)?),
                    ]));
                }
                let stmts = self.stmts(*lambda, lambda.top_level_stmts(db))?;
                Ok(node(
                    "lambda",
                    vec![
                        ("params", a(written)),
                        ("ret", self.w.ty(*ret)?),
                        ("body", a(stmts)),
                        ("ty", ty),
                    ],
                ))
            }
            ExprKind::Field { base, field } => match resolution {
                Some(
                    resolution @ (hir_nameres::Resolution::Ctor { .. }
                    | hir_nameres::Resolution::Builtin(_)
                    | hir_nameres::Resolution::ClassMethod { .. }
                    | hir_nameres::Resolution::Def {
                        kind: hir_nameres::DefResolutionKind::Function,
                        ..
                    }
                    | hir_nameres::Resolution::Field(_)),
                ) => self.value(body, id, Some(resolution), &ident_text(db, field), sem_ty),
                None if let Some((adt, index)) = self.struct_field(body, *base, field) => Ok(node(
                    "project",
                    vec![
                        ("base", self.expr(body, *base)?),
                        ("adt", s(self.w.def_name(adt))),
                        ("ctor", n(0)),
                        ("field", n(index)),
                        ("ty", ty),
                    ],
                )),
                _ if ident_text(db, field) == "length" => self.length(body, id, *base, sem_ty),
                _ => refuse("a field of a value"),
            },
            ExprKind::Index { base, .. } if self.is_storage_index_expr(body, *base) => {
                let (place, place_ty) = self.storage_index_place(body, id)?;
                // An element that is itself a collection is its place.
                let means = if ty_is_storage_collection(db, sem_ty) {
                    place
                } else {
                    let load_ty = Ty::function(db, vec![place_ty], sem_ty);
                    let callee = self.field_method("CanStore", "load", load_ty)?;
                    node(
                        "call",
                        vec![
                            ("callee", callee),
                            ("args", a(vec![place])),
                            ("ty", ty.clone()),
                        ],
                    )
                };
                Ok(node(
                    "sugar",
                    vec![
                        ("form", o(vec![("index", s("read"))])),
                        ("means", means),
                        ("ty", ty),
                    ],
                ))
            }
            ExprKind::Index { base, index } => self.index_read(body, id, *base, *index, sem_ty),
            ExprKind::Slice { base, start, end } => self.slice(body, *base, *start, *end, sem_ty),
            ExprKind::NewArray { len, .. } => self.new_array(body, *len, sem_ty),
            ExprKind::Array(elems) => self.array_literal(body, elems, sem_ty),
        }
    }

    fn pat(&mut self, body: FuncBody<'db>, id: Id<Pat<'db>>) -> R<SailJson> {
        let db = self.db();
        let pat = body.pats(db).get(id);
        let sem_ty = match self.index.pat_tys.get(&(body, id)) {
            Some(ty) => *ty,
            None => return refuse("a pattern without a type"),
        };
        let ty = self.w.ty(sem_ty)?;
        let resolution = self.index.pat_resolutions.get(&(body, id)).cloned();
        let args = |this: &mut Self, args: &[Id<Pat<'db>>]| -> R<SailJson> {
            Ok(a(args
                .iter()
                .map(|arg| this.pat(body, *arg))
                .collect::<R<Vec<_>>>()?))
        };
        match &pat.kind {
            PatKind::Wildcard => Ok(node("wild", vec![("ty", ty)])),
            PatKind::Var(name) => match resolution {
                Some(hir_nameres::Resolution::Builtin(hir_nameres::BuiltinKind::Constructor(
                    ctor,
                ))) => Ok(node(
                    "builtinCtor",
                    vec![
                        ("name", s(builtin_ctor(ctor))),
                        ("args", a(vec![])),
                        ("ty", ty),
                    ],
                )),
                Some(hir_nameres::Resolution::Ctor { ty: adt, index }) => {
                    Ok(self.ctor_pat(adt, index, a(vec![]), ty))
                }
                _ => {
                    let local = self.local(LocalKey::Pat(body, id));
                    Ok(node(
                        "var",
                        vec![
                            ("local", n(local)),
                            ("name", s(ident_text(db, name))),
                            ("ty", ty),
                        ],
                    ))
                }
            },
            PatKind::Lit(LitKind::Number(text) | LitKind::Hex(text)) => {
                let mut members = vec![("int", s(decimal(text)?))];
                if let Some(via) =
                    self.literal_via(self.index.integer_literal_pattern_evidence.get(&(body, id)))?
                {
                    members.push(("via", via));
                }
                members.push(("ty", ty));
                Ok(node("lit", members))
            }
            PatKind::Lit(LitKind::String(_)) => refuse("a string as a pattern"),
            PatKind::Lit(LitKind::Error) | PatKind::Error => refuse("a form that did not parse"),
            PatKind::Ctor { args: arg_pats, .. } => match resolution {
                Some(hir_nameres::Resolution::Ctor { ty: adt, index }) => {
                    let args = args(self, arg_pats)?;
                    Ok(self.ctor_pat(adt, index, args, ty))
                }
                Some(hir_nameres::Resolution::Builtin(hir_nameres::BuiltinKind::Constructor(
                    ctor,
                ))) => Ok(node(
                    "builtinCtor",
                    vec![
                        ("name", s(builtin_ctor(ctor))),
                        ("args", args(self, arg_pats)?),
                        ("ty", ty),
                    ],
                )),
                _ => refuse("a pattern whose constructor is not resolved"),
            },
            PatKind::Tuple { elems } => Ok(self.tuple_pat(body, elems)?.0),
            PatKind::ComptimeLabel { expr, .. } => {
                // A literal label already is its value. An arbitrary label
                // still needs its expression and stage in the pattern.
                let ExprKind::Lit(LitKind::Number(text) | LitKind::Hex(text)) =
                    &body.exprs(db).get(*expr).kind
                else {
                    return refuse("a comptime label as a pattern");
                };
                let mut members = vec![("int", s(decimal(text)?))];
                if let Some(via) =
                    self.literal_via(self.index.integer_literal_evidence.get(&(body, *expr)))?
                {
                    members.push(("via", via));
                }
                members.push(("ty", ty));
                Ok(node("lit", members))
            }
        }
    }

    fn ctor_pat(
        &self,
        adt: DefId<'db>,
        index: hir_nameres::CtorIndex,
        args: SailJson,
        ty: SailJson,
    ) -> SailJson {
        let SailJson::Obj(mut members) = self.ctor_ref(adt, index, ty) else {
            unreachable!("a constructor is written as an object");
        };
        members.insert(members.len() - 1, ("args".to_owned(), args));
        SailJson::Obj(members)
    }

    /// A tuple pattern as nested pairs, with its type.
    fn tuple_pat(&mut self, body: FuncBody<'db>, elems: &[Id<Pat<'db>>]) -> R<(SailJson, Ty<'db>)> {
        let db = self.db();
        let pat_ty = |this: &Self, pat: Id<Pat<'db>>| match this.index.pat_tys.get(&(body, pat)) {
            Some(ty) => Ok(*ty),
            None => refuse("a pattern without a type"),
        };
        match elems.split_first() {
            None => Ok((
                node(
                    "builtinCtor",
                    vec![
                        ("name", s("unit")),
                        ("args", a(vec![])),
                        ("ty", self.w.ty(Ty::unit(db))?),
                    ],
                ),
                Ty::unit(db),
            )),
            Some((head, [])) => Ok((self.pat(body, *head)?, pat_ty(self, *head)?)),
            Some((head, tail)) => {
                let head_ty = pat_ty(self, *head)?;
                let head = self.pat(body, *head)?;
                let (tail, tail_ty) = self.tuple_pat(body, tail)?;
                let pair_ty = Ty::named(
                    db,
                    TyCtor::Builtin(BuiltinTyCtor::Pair),
                    vec![head_ty, tail_ty],
                );
                Ok((
                    node(
                        "builtinCtor",
                        vec![
                            ("name", s("pair")),
                            ("args", a(vec![head, tail])),
                            ("ty", self.w.ty(pair_ty)?),
                        ],
                    ),
                    pair_ty,
                ))
            }
        }
    }

    fn stmts(&mut self, body: FuncBody<'db>, stmts: &[Id<Stmt<'db>>]) -> R<Vec<SailJson>> {
        stmts
            .iter()
            .map(|stmt| self.stmt(body, *stmt, false))
            .collect()
    }

    /// The statements of a branch, a loop's body or an arm. The source's
    /// braces are a block of their own in the tree; a region that is one
    /// block is written as that block's statements.
    fn region(&mut self, body: FuncBody<'db>, stmts: &[Id<Stmt<'db>>]) -> R<Vec<SailJson>> {
        if let [only] = stmts
            && let StmtKind::Block { body: inner } = &body.stmts(self.db()).get(*only).kind
        {
            return self.stmts(body, inner);
        }
        self.stmts(body, stmts)
    }

    fn stmt(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Stmt<'db>>,
        field_initializer: bool,
    ) -> R<SailJson> {
        let db = self.db();
        let stmt = body.stmts(db).get(id);
        match &stmt.kind {
            StmtKind::Let {
                comptime,
                name,
                init,
                ..
            } => {
                let sem_ty = match self.index.let_tys.get(&(body, id)) {
                    Some(ty) => *ty,
                    None => match init {
                        Some(init) => self.sem_ty(body, *init)?,
                        None => return refuse("a let without a type"),
                    },
                };
                let init = match init {
                    Some(init) => Some(self.expr(body, *init)?),
                    None => None,
                };
                let mut members = vec![
                    ("local", n(self.local(LocalKey::Let(body, id)))),
                    ("name", s(ident_text(db, name))),
                    ("ty", self.w.ty(sem_ty)?),
                ];
                if let Some(init) = init {
                    members.push(("init", init));
                }
                members.push((
                    "comptime",
                    SailJson::Bool(
                        comptime.is_some()
                            || ty_is_comptime(db, sem_ty)
                            || self.index.comptime_let_stmts.contains(&(body, id)),
                    ),
                ));
                Ok(node("let", members))
            }
            StmtKind::Return(value) => Ok(node(
                "return",
                match value {
                    Some(value) => vec![("value", self.expr(body, *value)?)],
                    None => vec![],
                },
            )),
            StmtKind::Expr(expr) => Ok(node("expr", vec![("e", self.expr(body, *expr)?)])),
            StmtKind::Assign { lhs, .. }
                if let Some(write) = self.result.member_write(body, *lhs) =>
            {
                self.member_write(write)
            }
            StmtKind::Assign { op, lhs, rhs, .. } => {
                let target = body.exprs(db).get(*lhs);
                if let ExprKind::Index { base, .. } = &target.kind
                    && self.is_storage_index_expr(body, *base)
                {
                    if *op != AssignOp::Plain {
                        return refuse("a compound assignment");
                    }
                    return self.storage_index_store(body, *lhs, *rhs);
                }
                if *op == AssignOp::Plain
                    && let ExprKind::Field { base, field } = &target.kind
                    && self.resolution(body, *lhs).is_none()
                    && let Some(hir_nameres::Resolution::Field(root)) = self.resolution(body, *base)
                    && let Some((adt, index)) = self.struct_field(body, *base, field)
                {
                    return self.struct_store(body, *lhs, *rhs, root, adt, index);
                }
                if *op == AssignOp::Plain
                    && let Some((place, base, index)) = self.index_target(body, *lhs)
                {
                    return self.index_store(body, place, base, index, *rhs);
                }
                let ExprKind::Ident(name) = &target.kind else {
                    return refuse(match &target.kind {
                        ExprKind::Index { .. } => "an assignment to an index",
                        ExprKind::Field { .. } => "an assignment to a field of a value",
                        _ => "an assignment to a form that is not a name",
                    });
                };
                let name = ident_text(db, name);
                let resolution = self.resolution(body, *lhs);
                if *op != AssignOp::Plain {
                    return refuse("a compound assignment");
                }
                if let Some(hir_nameres::Resolution::Field(field)) = resolution {
                    let (field_name, call) = if self.w.legacy_storage {
                        let value = self.expr(body, *rhs)?;
                        self.legacy_field_call(field, Some(value))?
                    } else {
                        let (place, place_ty, field_name) = self.field_ref(field)?;
                        let unit = Ty::unit(db);
                        let rhs_ty = self.sem_ty(body, *rhs)?;
                        let value = self.expr(body, *rhs)?;
                        let call = if matches!(body.exprs(db).get(*rhs).kind, ExprKind::Array(_)) {
                            self.std_call(
                                "storeArrayLit",
                                vec![(place, place_ty), (value, rhs_ty)],
                                unit,
                            )?
                        } else {
                            let assign_ty = Ty::function(db, vec![place_ty, rhs_ty], unit);
                            let callee = self.field_method("Assign", "assign", assign_ty)?;
                            node(
                                "call",
                                vec![
                                    ("callee", callee),
                                    ("args", a(vec![place, value])),
                                    ("ty", self.w.ty(unit)?),
                                ],
                            )
                        };
                        (field_name, call)
                    };
                    let mut members = vec![("form", o(vec![("fieldWrite", s(&field_name))]))];
                    if field_initializer {
                        let from = format!("{}.{field_name}", self.w.def_name(field.contract));
                        members.push((
                            "origin",
                            o(vec![(
                                "generated",
                                o(vec![
                                    ("kind", s("ContractFieldInitializer")),
                                    ("from", s(from)),
                                ]),
                            )]),
                        ));
                    }
                    members.push(("means", a(vec![node("expr", vec![("e", call)])])));
                    return Ok(node("sugar", members));
                }
                let value = self.expr(body, *rhs)?;
                self.assign_binding(resolution, name, value)
            }
            StmtKind::Match { scrutinees, arms } => {
                let scrutinees = scrutinees
                    .iter()
                    .map(|expr| self.expr(body, *expr))
                    .collect::<R<Vec<_>>>()?;
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let pats = arm
                            .pats
                            .iter()
                            .map(|pat| self.pat(body, *pat))
                            .collect::<R<Vec<_>>>()?;
                        Ok(o(vec![
                            ("pats", a(pats)),
                            ("body", a(self.region(body, &arm.body)?)),
                        ]))
                    })
                    .collect::<R<Vec<_>>>()?;
                Ok(node(
                    "match",
                    vec![("scrutinees", a(scrutinees)), ("arms", a(arms))],
                ))
            }
            StmtKind::For {
                init,
                cond,
                post,
                body: inner,
            } => Ok(node(
                "for",
                vec![
                    ("init", a(self.stmts(body, init)?)),
                    ("cond", self.expr(body, *cond)?),
                    ("post", a(self.stmts(body, post)?)),
                    ("body", a(self.region(body, inner)?)),
                ],
            )),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let (cond, then_body, else_body) = match self.view().if_stmt_match(body, id) {
                    Some(view) => (
                        view.cond,
                        view.then_body.to_vec(),
                        view.else_body.map(|body| body.to_vec()),
                    ),
                    None => (*cond, then_body.clone(), else_body.clone()),
                };
                let mut members = vec![
                    ("cond", self.expr(body, cond)?),
                    ("then", a(self.region(body, &then_body)?)),
                ];
                if let Some(else_body) = else_body {
                    members.push(("else", a(self.region(body, &else_body)?)));
                }
                Ok(node("if", members))
            }
            StmtKind::Block { body: inner } => {
                Ok(node("block", vec![("body", a(self.stmts(body, inner)?))]))
            }
            StmtKind::Assembly { body: yul } => {
                let mut functions = Vec::new();
                collect_yul_functions(db, yul, &mut functions);
                Ok(node(
                    "assembly",
                    vec![("body", a(self.yul_stmts(yul, &functions)?))],
                ))
            }
            StmtKind::Break => Ok(node("break", vec![])),
            StmtKind::Continue => Ok(node("continue", vec![])),
            StmtKind::Error => refuse("a form that did not parse"),
        }
    }

    /// What a name in assembly is: a local or a parameter of the function,
    /// or a name of the assembly's own.
    fn yul_name(&mut self, name: &SpannedElem<'db, Ident<'db>>) -> Vec<(&'static str, SailJson)> {
        let db = self.db();
        let text = ident_text(db, name);
        match self.assembly.get(name).cloned() {
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt })) => {
                vec![
                    ("local", n(self.local(LocalKey::Let(body, stmt)))),
                    ("name", s(text)),
                ]
            }
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern {
                body,
                pat,
            })) => vec![
                ("local", n(self.local(LocalKey::Pat(body, pat)))),
                ("name", s(text)),
            ],
            Some(hir_nameres::Resolution::Param(param)) if param.body == self.root => vec![
                ("index", n(param.index.as_u32() as usize)),
                ("name", s(text)),
            ],
            Some(hir_nameres::Resolution::Param(param)) => vec![
                (
                    "local",
                    n(self.local(LocalKey::Param(param.body, param.index.as_u32()))),
                ),
                ("name", s(text)),
            ],
            _ => vec![("yul", s(text))],
        }
    }

    fn yul_names(&mut self, names: &[SpannedElem<'db, Ident<'db>>]) -> SailJson {
        a(names.iter().map(|name| o(self.yul_name(name))).collect())
    }

    fn yul_stmts(&mut self, stmts: &[YulStmt<'db>], functions: &[String]) -> R<Vec<SailJson>> {
        stmts
            .iter()
            .map(|stmt| self.yul_stmt(stmt, functions))
            .collect()
    }

    fn yul_stmt(&mut self, stmt: &YulStmt<'db>, functions: &[String]) -> R<SailJson> {
        let db = self.db();
        Ok(match &stmt.kind {
            YulStmtKind::Block(body) => {
                node("block", vec![("body", a(self.yul_stmts(body, functions)?))])
            }
            YulStmtKind::Let { names, init } => {
                let binders = names
                    .iter()
                    .map(|name| o(vec![("yul", s(ident_text(db, name)))]))
                    .collect();
                let mut members = vec![("names", a(binders))];
                if let Some(init) = init {
                    members.push(("init", self.yul_expr(init, functions)?));
                }
                node("let", members)
            }
            YulStmtKind::Assign { names, value } => node(
                "assign",
                vec![
                    ("names", self.yul_names(names)),
                    ("value", self.yul_expr(value, functions)?),
                ],
            ),
            YulStmtKind::Expr(expr) => node("expr", vec![("e", self.yul_expr(expr, functions)?)]),
            YulStmtKind::If { cond, body } => node(
                "if",
                vec![
                    ("cond", self.yul_expr(cond, functions)?),
                    ("body", a(self.yul_stmts(body, functions)?)),
                ],
            ),
            YulStmtKind::For {
                init,
                cond,
                post,
                body,
            } => node(
                "for",
                vec![
                    ("init", a(self.yul_stmts(init, functions)?)),
                    ("cond", self.yul_expr(cond, functions)?),
                    ("post", a(self.yul_stmts(post, functions)?)),
                    ("body", a(self.yul_stmts(body, functions)?)),
                ],
            ),
            YulStmtKind::Switch {
                expr,
                cases,
                default,
            } => {
                let cases = cases
                    .iter()
                    .map(|case| {
                        Ok(o(vec![
                            ("lit", yul_lit(&case.lit)?),
                            ("body", a(self.yul_stmts(&case.body, functions)?)),
                        ]))
                    })
                    .collect::<R<Vec<_>>>()?;
                let mut members = vec![
                    ("value", self.yul_expr(expr, functions)?),
                    ("cases", a(cases)),
                ];
                if let Some(default) = default {
                    members.push(("default", a(self.yul_stmts(default, functions)?)));
                }
                node("switch", members)
            }
            YulStmtKind::FunctionDef {
                name,
                params,
                rets,
                body,
            } => node(
                "function",
                vec![
                    ("name", s(ident_text(db, name))),
                    (
                        "params",
                        a(params.iter().map(|name| s(ident_text(db, name))).collect()),
                    ),
                    (
                        "rets",
                        a(rets.iter().map(|name| s(ident_text(db, name))).collect()),
                    ),
                    ("body", a(self.yul_stmts(body, functions)?)),
                ],
            ),
            YulStmtKind::Leave => node("leave", vec![]),
            YulStmtKind::Break => node("break", vec![]),
            YulStmtKind::Continue => node("continue", vec![]),
            YulStmtKind::Error => return refuse("assembly that did not parse"),
        })
    }

    fn yul_expr(&mut self, expr: &YulExpr<'db>, functions: &[String]) -> R<SailJson> {
        let db = self.db();
        Ok(match &expr.kind {
            YulExprKind::Lit(lit) => yul_lit(lit)?,
            YulExprKind::Ident(name) => {
                let members = self.yul_name(name);
                let kind = match members.first() {
                    Some(("local", _)) => "local",
                    Some(("index", _)) => "param",
                    _ => "yul",
                };
                node(kind, members)
            }
            YulExprKind::Call { name, args } => {
                let text = ident_text(db, name);
                let callee = if functions.contains(&text) {
                    o(vec![("function", s(text))])
                } else {
                    o(vec![("opcode", s(text))])
                };
                let args = args
                    .iter()
                    .map(|arg| self.yul_expr(arg, functions))
                    .collect::<R<Vec<_>>>()?;
                node("call", vec![("name", callee), ("args", a(args))])
            }
            YulExprKind::Error => return refuse("assembly that did not parse"),
        })
    }
}

/// What a string literal's spelling stands for.
fn string_value(text: &str) -> R<String> {
    match hir::string_literal::decode_string_literal(text) {
        Some(value) => Ok(value),
        None => refuse("a string literal that does not decode"),
    }
}

fn yul_lit(lit: &YulLitKind) -> R<SailJson> {
    Ok(match lit {
        YulLitKind::Number(text) | YulLitKind::Hex(text) => {
            node("lit", vec![("int", s(decimal(text)?))])
        }
        YulLitKind::String(text) => node("str", vec![("value", s(string_value(text)?))]),
        YulLitKind::Bool(value) => node("bool", vec![("value", SailJson::Bool(*value))]),
        YulLitKind::Error => return refuse("assembly that did not parse"),
    })
}

fn collect_yul_functions<'db>(db: &'db dyn Db, stmts: &[YulStmt<'db>], out: &mut Vec<String>) {
    for stmt in stmts {
        match &stmt.kind {
            YulStmtKind::FunctionDef { name, body, .. } => {
                out.push(ident_text(db, name));
                collect_yul_functions(db, body, out);
            }
            YulStmtKind::Block(body) | YulStmtKind::If { body, .. } => {
                collect_yul_functions(db, body, out);
            }
            YulStmtKind::For {
                init, post, body, ..
            } => {
                collect_yul_functions(db, init, out);
                collect_yul_functions(db, post, out);
                collect_yul_functions(db, body, out);
            }
            YulStmtKind::Switch { cases, default, .. } => {
                for case in cases {
                    collect_yul_functions(db, &case.body, out);
                }
                if let Some(default) = default {
                    collect_yul_functions(db, default, out);
                }
            }
            _ => {}
        }
    }
}

fn derived_kind(kind: &DerivedClauseKind<'_>) -> &'static str {
    match kind {
        DerivedClauseKind::Generic { .. } => "Generic",
        DerivedClauseKind::MethodFields { .. } => "MethodFields",
        DerivedClauseKind::AbiAttribs { .. } => "AbiAttribs",
        DerivedClauseKind::AbiEncode { .. } => "AbiEncode",
        DerivedClauseKind::AbiDecode { .. } => "AbiDecode",
        DerivedClauseKind::StorageSize { .. } => "StorageSize",
        DerivedClauseKind::CanStore { .. } => "CanStore",
        DerivedClauseKind::CanWrite { .. } => "CanWrite",
        DerivedClauseKind::Class { .. } => "Class",
        DerivedClauseKind::Closure => "Closure",
    }
}
