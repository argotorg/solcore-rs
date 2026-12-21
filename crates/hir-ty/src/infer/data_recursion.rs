//! A data type must not contain itself.
//!
//! A value of a data type holds the values at the stored positions of its
//! constructors' fields: the field type itself, each element of a tuple, both
//! arguments of `pair` and `sum`, the parameters and result of a function type,
//! the type under `comptime`, and each argument of a data type at a parameter
//! which that data type stores. A data type stores a parameter that occurs at a
//! stored position of one of its fields; this is the least fixed point over the
//! data types of every module reachable from the checked one.
//!
//! A data type contains the data types at the stored positions of its fields.
//! One that contains itself, directly or through other data types, has no
//! finite layout: it gets one diagnostic, in its own module, at the first field
//! in source order whose type leads back to it. A parameter that is not stored,
//! such as `memory<t>`'s, whose value is a word, lets recursion through.
//!
//! The result depends on the declarations alone. A cycle runs only through
//! modules that the checked module imports, directly or not, so every module
//! that checks one of its types sees the same cycle.
//!
//! The check reads each field with its aliases expanded. A field whose aliases
//! do not expand has no stored positions to read: its alias errors are
//! reported in the data type's module, so it never counts as storing nothing.

use super::*;

struct DataType<'db> {
    module: ModuleId<'db>,
    name: String,
    /// The binder index of each type parameter, in declaration order.
    params: Vec<u32>,
    /// Each field's type and its source span, in source order.
    fields: Vec<(Ty<'db>, LabelSpan)>,
}

/// One diagnostic for each data type declared in `module` that contains itself.
pub(super) fn recursive_data_diagnostics<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> Vec<TypeckDiagnostic> {
    let (order, types) = reachable_data_types(db, module);
    if !types.values().any(|data| data.module == module) {
        return Vec::new();
    }
    let stores = stored_parameters(db, &types);
    // The data types at the stored positions of each field, in walk order.
    let contained = order
        .iter()
        .map(|def| {
            let fields = types[def]
                .fields
                .iter()
                .map(|(ty, _)| {
                    let mut found = Vec::new();
                    walk_stored(db, *ty, &stores, &mut |_| {}, &mut |adt| {
                        if !found.contains(&adt) {
                            found.push(adt);
                        }
                    });
                    found
                })
                .collect::<Vec<_>>();
            (*def, fields)
        })
        .collect::<FxHashMap<_, _>>();
    let edges = contained
        .iter()
        .map(|(def, fields)| {
            let mut next = Vec::new();
            for adt in fields.iter().flatten() {
                if !next.contains(adt) {
                    next.push(*adt);
                }
            }
            (*def, next)
        })
        .collect::<FxHashMap<_, _>>();

    let mut diagnostics = Vec::new();
    for def in order.iter().filter(|def| types[*def].module == module) {
        let data = &types[def];
        let closing = data
            .fields
            .iter()
            .zip(&contained[def])
            .find_map(|((_, span), adts)| {
                adts.iter()
                    .find_map(|adt| path_between(*adt, *def, &edges).map(|path| (span, path)))
            });
        let Some((span, path)) = closing else {
            continue;
        };
        let name = |def: &DefId<'db>| {
            types
                .get(def)
                .map_or_else(|| "?".to_owned(), |data| data.name.clone())
        };
        diagnostics.push(TypeckDiagnostic::RecursiveDataType {
            span: span.clone(),
            ty: data.name.clone(),
            path: path.iter().map(name).collect(),
        });
    }
    diagnostics
}

/// The alias errors met while expanding the fields of the data types declared
/// in `module`, as the check reads them.
pub(super) fn data_field_alias_diagnostics<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> Vec<TypeckDiagnostic> {
    let Some(hir_module) = module_hir(db, module) else {
        return Vec::new();
    };
    let mut errors = Vec::new();
    for adt in declared_adts(db, hir_module) {
        for index in 0..adt.ctors(db).len() {
            for error in adt_ctor_alias_errors(
                db,
                module,
                adt.def_id_value(db),
                hir_nameres::CtorIndex::from_usize(index),
            ) {
                if !errors.contains(&error) {
                    errors.push(error);
                }
            }
        }
    }
    errors.into_iter().map(alias_error_to_diagnostic).collect()
}

/// The data types declared in `module`, its contracts' included, in source
/// order.
fn declared_adts<'db>(db: &'db dyn Db, module: Module<'db>) -> Vec<AdtDef<'db>> {
    let mut adts = Vec::new();
    for item in module.items(db) {
        match item {
            Item::AdtDef(adt) => adts.push(*adt),
            Item::ContractDef(contract) => {
                for item in contract.items(db) {
                    if let ContractItem::AdtDef(adt) = item {
                        adts.push(*adt);
                    }
                }
            }
            _ => {}
        }
    }
    adts
}

/// The data types declared in the modules reachable from `module`, with the
/// order in which they are declared.
fn reachable_data_types<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> (Vec<DefId<'db>>, FxHashMap<DefId<'db>, DataType<'db>>) {
    let mut order = Vec::new();
    let mut types = FxHashMap::default();
    for reachable in nameres::reachable_modules(db, module) {
        let Some(hir_module) = module_hir(db, reachable) else {
            continue;
        };
        for adt in declared_adts(db, hir_module) {
            let def = adt.def_id_value(db);
            if types.contains_key(&def) {
                continue;
            }
            let mut params = Vec::new();
            let mut fields = Vec::new();
            for (index, ctor) in adt.ctors(db).iter().enumerate() {
                let Some(scheme) = adt_ctor_scheme(
                    db,
                    reachable,
                    def,
                    hir_nameres::CtorIndex::from_usize(index),
                ) else {
                    continue;
                };
                let TyKind::Function {
                    params: field_tys,
                    ret,
                } = scheme.body(db).ty(db).kind(db).clone()
                else {
                    continue;
                };
                if let TyKind::Named { args, .. } = ret.kind(db) {
                    params = args
                        .iter()
                        .map(|arg| match arg.kind(db) {
                            TyKind::BoundVar(var) => var.index,
                            _ => u32::MAX,
                        })
                        .collect();
                }
                let spans = field_type_refs(db, ctor)
                    .into_iter()
                    .map(|ty| LabelSpan::from_span(db, ty.span(db)));
                fields.extend(field_tys.into_iter().zip(spans));
            }
            order.push(def);
            types.insert(
                def,
                DataType {
                    module: reachable,
                    name: ident_text(db, &adt.name_elem(db)),
                    params,
                    fields,
                },
            );
        }
    }
    (order, types)
}

/// The source type of each field of `ctor`, in source order.
fn field_type_refs<'db>(db: &'db dyn Db, ctor: &AdtCtor<'db>) -> Vec<TypeRef<'db>> {
    let fields = *ctor.fields.atom();
    match ctor.field_count {
        0 => Vec::new(),
        1 => vec![fields],
        count => match fields.kind(db) {
            TypeRefKind::Tuple { elems } if elems.atom().len() == count => elems.atom().to_vec(),
            _ => vec![fields; count],
        },
    }
}

/// The parameters, by position, that each data type stores: the least fixed
/// point over all of them.
fn stored_parameters<'db>(
    db: &'db dyn Db,
    types: &FxHashMap<DefId<'db>, DataType<'db>>,
) -> FxHashMap<DefId<'db>, FxHashSet<usize>> {
    let mut stores = types
        .keys()
        .map(|def| (*def, FxHashSet::default()))
        .collect::<FxHashMap<_, _>>();
    loop {
        let mut changed = false;
        for (def, data) in types {
            let mut found = Vec::new();
            for (ty, _) in &data.fields {
                walk_stored(
                    db,
                    *ty,
                    &stores,
                    &mut |var| {
                        if let Some(position) = data.params.iter().position(|param| *param == var) {
                            found.push(position);
                        }
                    },
                    &mut |_| {},
                );
            }
            let stored = stores.get_mut(def).expect("every data type has an entry");
            for position in found {
                changed |= stored.insert(position);
            }
        }
        if !changed {
            return stores;
        }
    }
}

/// Visits the type variables and the data types at the stored positions of `ty`.
fn walk_stored<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    stores: &FxHashMap<DefId<'db>, FxHashSet<usize>>,
    on_var: &mut dyn FnMut(u32),
    on_adt: &mut dyn FnMut(DefId<'db>),
) {
    match ty.kind(db) {
        TyKind::BoundVar(var) => on_var(var.index),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair | BuiltinTyCtor::Sum),
            args,
        }
        | TyKind::Tuple(args) => {
            for arg in args {
                walk_stored(db, *arg, stores, on_var, on_adt);
            }
        }
        TyKind::Named {
            ctor:
                TyCtor::User(UserTyCtor {
                    def,
                    kind: UserTyCtorKind::Adt,
                }),
            args,
        } => {
            on_adt(*def);
            let stored = stores.get(def);
            for (position, arg) in args.iter().enumerate() {
                if stored.is_some_and(|stored| stored.contains(&position)) {
                    walk_stored(db, *arg, stores, on_var, on_adt);
                }
            }
        }
        TyKind::Function { params, ret } => {
            for param in params {
                walk_stored(db, *param, stores, on_var, on_adt);
            }
            walk_stored(db, *ret, stores, on_var, on_adt);
        }
        TyKind::Comptime(inner) => walk_stored(db, *inner, stores, on_var, on_adt),
        // The other builtins take no argument. An alias is expanded before this
        // check, and a contract type has no layout of its own.
        TyKind::Named { .. } | TyKind::Error | TyKind::Unknown => {}
    }
}

/// The shortest path of "contains" steps from `from` to `to`, both included,
/// taking each data type's steps in source order.
fn path_between<'db>(
    from: DefId<'db>,
    to: DefId<'db>,
    edges: &FxHashMap<DefId<'db>, Vec<DefId<'db>>>,
) -> Option<Vec<DefId<'db>>> {
    if from == to {
        return Some(vec![from]);
    }
    let mut parent = FxHashMap::default();
    let mut queue = std::collections::VecDeque::from([from]);
    parent.insert(from, from);
    while let Some(current) = queue.pop_front() {
        for next in edges.get(&current).into_iter().flatten() {
            if parent.contains_key(next) {
                continue;
            }
            parent.insert(*next, current);
            if *next == to {
                let mut path = vec![to];
                let mut at = to;
                while at != from {
                    at = parent[&at];
                    path.push(at);
                }
                path.reverse();
                return Some(path);
            }
            queue.push_back(*next);
        }
    }
    None
}
