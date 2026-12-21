use super::derived_generic::AdtDeriveInfo;
use super::*;

/// Definitions needed to synthesize the storage instances backed by a
/// compiler-owned `Generic` representation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub(super) struct DerivedStorageClauseSource<'db> {
    /// Marker exported by `std.StorageGeneric`.
    pub marker: DefId<'db>,
    /// `StorageSize` class.
    pub storage_size: DefId<'db>,
    /// `CanStore` class.
    pub can_store: DefId<'db>,
    /// Write class, when the storage library supplies it.
    pub can_write: Option<DefId<'db>>,
    /// `storage<ty>` data type.
    pub storage: DefId<'db>,
}

pub(super) fn visible_storage_clause_source<'db>(
    db: &'db dyn Db,
    env: &nameres::ModuleImportSurface<'db>,
) -> Option<DerivedStorageClauseSource<'db>> {
    let lookup = |name: &str| visible_named_def(db, env, name);
    storage_clause_source_from_lookup(db, lookup)
}

/// Builds the storage obligation carried by a contract field declaration.
///
/// A field is addressed uniformly through `storage<field_ty>`, but mappings
/// and storage arrays load back as slot handles while strings and bytes load
/// into memory. A field needs its reader even if nobody reads it.
pub(crate) fn contract_field_storage_predicate<'db>(
    db: &'db dyn Db,
    env: &nameres::ModuleImportSurface<'db>,
    field_ty: Ty<'db>,
) -> Option<Pred<'db>> {
    // A consumer need not import the StorageDeriving marker: the concrete
    // derived clause belongs to the ADT's definition module.  Field typing only
    // needs the ordinary storage class and handle constructor visible at the
    // use site.
    let can_store = visible_named_def(db, env, "CanStore")?;
    let storage = visible_named_def(db, env, "storage")?;
    class_named(db, can_store, "CanStore")?;
    adt_named(db, storage, "storage")?;
    let storage_ty = Ty::named(
        db,
        TyCtor::User(crate::UserTyCtor {
            def: storage,
            kind: crate::UserTyCtorKind::Adt,
        }),
        vec![field_ty],
    );
    let loaded_ty = match field_ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::User(user),
            ..
        } if crate::support::is_canonical_std_def_named(db, user.def, "mapping")
            || crate::support::is_canonical_std_def_named(db, user.def, "array") =>
        {
            storage_ty
        }
        TyKind::Named {
            ctor: TyCtor::User(user),
            ..
        } if crate::support::is_canonical_std_def_named(db, user.def, "string")
            || crate::support::is_canonical_std_def_named(db, user.def, "bytes") =>
        {
            let memory = crate::support::canonical_std_adt_def(db, "memory")?;
            Ty::named(
                db,
                TyCtor::User(crate::UserTyCtor {
                    def: memory,
                    kind: crate::UserTyCtorKind::Adt,
                }),
                vec![field_ty],
            )
        }
        _ => field_ty,
    };
    Some(Pred::in_class(
        db,
        ClassId::User(can_store),
        storage_ty,
        vec![loaded_ty],
    ))
}

pub(super) fn access_kind<'db>(
    clause: &ProgramClause<'db>,
) -> Option<(DerivedClauseKind<'db>, DefId<'db>)> {
    match clause.origin {
        ClauseOrigin::Derived(
            kind @ (DerivedClauseKind::CanStore { adt, .. }
            | DerivedClauseKind::CanWrite { adt, .. }),
        ) => Some((kind, adt)),
        _ => None,
    }
}

/// A store can forward exactly the writer for its own slot and value.
pub fn is_store_writer<'db>(db: &'db dyn Db, reader: Pred<'db>, writer: Pred<'db>) -> bool {
    matches!((reader.kind(db), writer.kind(db)), (
        PredKind::InClass { class: ClassId::User(read), main, args },
        PredKind::InClass { class: ClassId::User(write), main: slot, args: values },
    ) if main == slot && args == values
        && (crate::support::sibling_class(db, *read, "CanWrite") == Some(*write)
            || crate::support::is_canonical_std_def_named(db, *write, "CanWrite")))
}

fn storage_method_scheme<'db>(
    db: &'db dyn Db,
    class: DefId<'db>,
    name: String,
) -> Option<TyScheme<'db>> {
    if let Some(id) = nameres::module_id_for_source_file(db, class.file(db)) {
        crate::infer::class_method_scheme(db, id, class, name)
    } else {
        let module = parse_file_to_hir(db, class.file(db)).module(db);
        crate::infer::class_method_scheme_in_hir_module(db, module, class, name)
    }
}

/// Forwarding uses the caller's dictionary, but still needs a callable
/// `write` with the same arguments and result and no further premises.
fn can_forward_store<'db>(db: &'db dyn Db, writer: Pred<'db>, store: TyScheme<'db>) -> bool {
    let PredKind::InClass {
        class: ClassId::User(class),
        ..
    } = writer.kind(db)
    else {
        return false;
    };
    storage_method_scheme(db, *class, "write".to_owned()).is_some_and(|write| {
        write.binder_count(db) == store.binder_count(db)
            && write.body(db).ty(db) == store.body(db).ty(db)
            && write.body(db).preds(db).as_slice() == [writer]
    })
}

/// Methods of one storage trait are generated as a unit. A load and a
/// direct store share a representation dictionary. A store with its own
/// writer premise needs no dictionary from the representation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, salsa::SalsaValue)]
enum AccessMethods {
    Delegate,
    ForwardOnly,
}

#[salsa::tracked(returns(clone))]
fn access_methods<'db>(db: &'db dyn Db, def: DefId<'db>) -> Option<AccessMethods> {
    let module = parse_file_to_hir(db, def.file(db)).module(db);
    let class = module.items(db).iter().find_map(|item| match item {
        Item::ClassDef(class) if class.def_id_value(db) == def => Some(*class),
        _ => None,
    })?;
    if !class.super_preds(db).is_empty() || class.type_var_elems(db).len() != 2 {
        return None;
    }
    // A methodless declaration represents the operation itself.
    if class.methods(db).is_empty() {
        return Some(AccessMethods::Delegate);
    }
    let mut plan = AccessMethods::ForwardOnly;
    let name = def.name(db)?;
    for sig in class.methods(db) {
        if !sig.type_vars.is_empty() {
            return None;
        }
        let method = ident_text(db, &sig.name);
        let scheme = storage_method_scheme(db, def, method.clone())?;
        let body = scheme.body(db);
        let (head, own) = body.preds(db).split_first()?;
        let PredKind::InClass { main, args, .. } = head.kind(db) else {
            return None;
        };
        let [value] = args.as_slice() else {
            return None;
        };
        let TyKind::Function { params, ret } = body.ty(db).kind(db) else {
            return None;
        };
        let writes_value = params.as_slice() == [*main, *value];
        match (name.as_str(), method.as_str(), own) {
            ("CanStore", "load", []) if params.as_slice() == [*main] && ret == value => {}
            ("CanStore", "store", []) | ("CanWrite", "write", []) if writes_value => {
                // The delegated result passes through without conversion.
                let mut vars = FxHashSet::default();
                collect_ty_vars(db, *ret, &mut vars);
                if !vars.is_empty() {
                    return None;
                }
            }
            ("CanStore", "store", [writer])
                if writes_value
                    && is_store_writer(db, *head, *writer)
                    && can_forward_store(db, *writer, scheme) =>
            {
                continue;
            }
            _ => return None,
        }
        plan = AccessMethods::Delegate;
    }
    Some(plan)
}

struct AccessCandidate<'a, 'db> {
    clause: &'a ProgramClause<'db>,
    owner: BaseTraitEnvId<'db>,
    kind: DerivedClauseKind<'db>,
    methods: Option<AccessMethods>,
    givens: LocalGivensId<'db>,
    goal: Pred<'db>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, salsa::SalsaValue)]
enum AccessFailure {
    Missing,
    Ambiguous,
    Undecided,
    Exhausted,
    Open,
    Cyclic,
    UnsupportedMethods,
}

#[derive(Debug, Clone, PartialEq, Eq, salsa::SalsaValue)]
pub(super) struct RejectedAccess<'db> {
    clause: ProgramClause<'db>,
    goal: Pred<'db>,
    reason: AccessFailure,
}

impl<'db> AccessCandidate<'_, 'db> {
    fn rejected(&self, reason: AccessFailure) -> RejectedAccess<'db> {
        RejectedAccess {
            clause: self.clause.clone(),
            goal: self.goal,
            reason,
        }
    }
}

/// Rigid parameters keep a solution for one instantiation from proving a
/// generic body. Only the impl's own assumptions are in scope.
fn access_proof<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    goal: Pred<'db>,
) -> (Solution<'db>, Option<AccessFailure>) {
    let report = solve_report(db, env, canonical_goal(db, goal));
    let failure = match &report.solution {
        _ if report.exhausted => Some(AccessFailure::Exhausted),
        _ if report.undecided_default.is_some() => Some(AccessFailure::Undecided),
        Solution::NoSolution => Some(AccessFailure::Missing),
        Solution::Ambiguous { .. } => Some(AccessFailure::Ambiguous),
        Solution::Unique { subst, evidence } => {
            (!solver_answer_is_closed_over_goal(db, goal, env, subst, evidence))
                .then_some(AccessFailure::Open)
        }
    };
    (report.solution, failure)
}

fn access_candidates<'a, 'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
    clauses: &'a [ProgramClause<'db>],
) -> Vec<AccessCandidate<'a, 'db>> {
    if !clauses.iter().any(|clause| access_kind(clause).is_some()) {
        return Vec::new();
    }
    let mut reps = FxHashMap::default();
    for clause in clauses.iter() {
        if let ClauseOrigin::Derived(DerivedClauseKind::Generic { adt }) = clause.origin
            && let PredKind::InClass { args, .. } = clause.head.kind(db)
            && let [rep] = args.as_slice()
        {
            reps.insert(adt, *rep);
        }
    }
    let mut candidates = Vec::new();
    for clause in clauses.iter() {
        let Some((kind, adt)) = access_kind(clause) else {
            continue;
        };
        let PredKind::InClass {
            class: ClassId::User(class),
            main,
            ..
        } = clause.head.kind(db)
        else {
            continue;
        };
        let TyKind::Named { ctor, .. } = main.kind(db) else {
            continue;
        };
        let rep = reps[&adt];
        let owner = nameres::module_id_for_source_file(db, adt.file(db))
            .map(|module| trait_env_for_module(db, module).base(db))
            .unwrap_or(base);
        candidates.push(AccessCandidate {
            clause,
            owner,
            kind,
            methods: access_methods(db, *class),
            givens: LocalGivensId::new(db, clause.conditions.clone()),
            goal: Pred::in_class(
                db,
                ClassId::User(*class),
                Ty::named(db, *ctor, vec![rep]),
                vec![rep],
            ),
        });
    }

    candidates
}

/// A new impl can displace a default or make a handwritten choice ambiguous.
/// Follow the selected dictionaries (both alternatives for an ambiguity)
/// to distinguish the participants in a cycle from wrappers outside it.
fn depends_on_itself<'db>(
    root: DerivedClauseKind<'db>,
    proofs: &FxHashMap<DerivedClauseKind<'db>, Solution<'db>>,
) -> bool {
    let mut pending = Vec::new();
    let mut visited = FxHashSet::default();
    let mut follow = |kind, pending: &mut Vec<_>| {
        if !visited.insert(kind) {
            return;
        }
        match proofs.get(&kind) {
            Some(Solution::Unique { evidence, .. }) => pending.push(evidence),
            Some(Solution::Ambiguous { candidates }) => {
                pending.extend(candidates.iter().map(|candidate| &candidate.evidence));
            }
            _ => {}
        }
    };
    follow(root, &mut pending);
    while let Some(evidence) = pending.pop() {
        match evidence {
            Evidence::Derived {
                kind, sub_evidence, ..
            } => {
                if *kind == root {
                    return true;
                }
                follow(*kind, &mut pending);
                pending.extend(sub_evidence);
            }
            Evidence::Instance { sub_evidence, .. } => pending.extend(sub_evidence),
            Evidence::Superclass { child, .. } => pending.push(child),
            Evidence::Builtin { .. } => {}
        }
    }
    false
}

/// Start with no access impls. A method can use only impls proved in the
/// preceding round and visible in its defining module. The admission round
/// lets us keep an earlier, independently justified proof if a later impl
/// replaces it with a circular one.
pub(super) fn retain_buildable_storage_access<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
    clauses: &mut Vec<ProgramClause<'db>>,
) -> Vec<RejectedAccess<'db>> {
    let mut candidates = access_candidates(db, base, clauses);
    if candidates.is_empty() {
        return Vec::new();
    }
    let mut imported = FxHashMap::default();
    let mut proven = FxHashMap::default();
    let mut withdrawals = FxHashSet::default();
    let mut rejected = Vec::new();
    for round in 0usize.. {
        let mut environments = FxHashMap::default();
        let mut proofs = FxHashMap::default();
        let mut next = FxHashMap::default();
        let mut failures = Vec::new();
        for candidate in &candidates {
            let admitted = proven.get(&candidate.kind).copied().unwrap_or(round);
            match candidate.methods {
                Some(AccessMethods::ForwardOnly) => {
                    next.insert(candidate.kind, admitted);
                    continue;
                }
                None => {
                    failures.push((candidate, AccessFailure::UnsupportedMethods));
                    continue;
                }
                Some(AccessMethods::Delegate) => {}
            }
            let owner = candidate.owner;
            let visible = *environments.entry(owner).or_insert_with(|| {
                let source = if owner == base {
                    &*clauses
                } else {
                    imported
                        .entry(owner)
                        .or_insert_with(|| env::trait_env_candidates(db, owner))
                };
                env::storage_derivation_base(db, source, &proven)
            });
            let env = TraitEnvId::new(db, visible, candidate.givens);
            let (proof, failure) = access_proof(db, env, candidate.goal);
            proofs.insert(candidate.kind, proof);
            if let Some(reason) = failure {
                failures.push((candidate, reason));
            } else {
                next.insert(candidate.kind, admitted);
            }
        }

        // A lost proof may return when an ambiguity clears. Only a
        // repeated withdrawal shows that the choices oscillate.
        let repeated_loss = proven.keys().any(|kind| !next.contains_key(kind))
            && !withdrawals.insert(
                candidates
                    .iter()
                    .map(|candidate| next.contains_key(&candidate.kind))
                    .collect::<Vec<_>>(),
            );
        if next == proven || repeated_loss {
            let mut unstable = proven
                .keys()
                .copied()
                .filter(|kind| depends_on_itself(*kind, &proofs))
                .collect::<FxHashSet<_>>();
            if let Some(last) = unstable.iter().map(|kind| proven[kind]).max() {
                unstable.retain(|kind| proven[kind] == last);
            } else if repeated_loss {
                // A missing prerequisite has no evidence tree to follow.
                unstable.extend(
                    proven
                        .keys()
                        .filter(|kind| !next.contains_key(kind))
                        .copied(),
                );
            } else {
                rejected.extend(
                    failures
                        .into_iter()
                        .map(|(candidate, reason)| candidate.rejected(reason)),
                );
                break;
            }
            candidates.retain(|candidate| {
                if unstable.contains(&candidate.kind) {
                    rejected.push(candidate.rejected(AccessFailure::Cyclic));
                    return false;
                }
                true
            });
            withdrawals.clear();
            next.clear();
        }
        proven = next;
    }
    clauses.retain(|clause| access_kind(clause).is_none_or(|(kind, _)| proven.contains_key(&kind)));
    rejected
}

impl AccessFailure {
    fn description(self) -> &'static str {
        match self {
            Self::Missing => "has no matching impl",
            Self::Ambiguous => "is ambiguous",
            Self::Undecided => "depends on the choice of a default impl",
            Self::Exhausted => "exhausted the solver's fuel",
            Self::Open => "leaves existential type variables unresolved",
            Self::UnsupportedMethods => "has methods the compiler cannot derive",
            Self::Cyclic => "depends on a cycle of derived impls",
        }
    }
}

/// Explain a rejected declaration using its original goal, including its
/// rigid parameters. An existing generic impl can instead be inapplicable
/// because a concrete type argument lacks one of its required operations.
pub(crate) fn storage_access_note<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    pred: Pred<'db>,
    names: &[String],
) -> Option<String> {
    let PredKind::InClass {
        class: ClassId::User(class),
        main,
        args,
    } = pred.kind(db)
    else {
        return None;
    };
    let (pred, operation) = match class.name(db)?.as_str() {
        "CanStore" => (pred, "CanStore"),
        "CanWrite" => (pred, "CanWrite"),
        "Assign" if crate::support::is_canonical_std_def_named(db, *class, "Assign") => {
            let writer = crate::support::sibling_class(db, *class, "CanWrite")?;
            (
                Pred::in_class(db, ClassId::User(writer), *main, args.clone()),
                "CanWrite",
            )
        }
        _ => return None,
    };
    let resolved = env::resolved_trait_clauses(db, env.base(db));
    if let Some(failure) = resolved
        .rejected
        .iter()
        .find(|failure| clause_conditions_for_goal(db, &failure.clause, pred).is_some())
    {
        if failure.reason == AccessFailure::UnsupportedMethods {
            return Some(format!(
                "the trait `{operation}` {}",
                failure.reason.description()
            ));
        }
        let (_, adt) = access_kind(&failure.clause)?;
        let module = parse_file_to_hir(db, adt.file(db)).module(db);
        let info = local_adt_infos(db, module)
            .into_iter()
            .find(|info| info.adt.def_id_value(db) == adt)?;
        let params = info
            .type_vars
            .iter()
            .map(|var| (*var.name.atom()).text(db).to_owned())
            .collect::<Vec<_>>();
        let goal = display_pred_source(db, failure.goal, &params);
        return Some(format!(
            "cannot derive `{operation}` because the representation requires `{goal}`, which {} in the defining module",
            failure.reason.description()
        ));
    }
    let conditions = resolved
        .clauses
        .iter()
        .filter(|clause| access_kind(clause).is_some())
        .find_map(|clause| clause_conditions_for_goal(db, clause, pred))?;
    conditions.into_iter().find_map(|goal| {
        let (_, reason) = access_proof(db, env, goal);
        let reason = reason?;
        let goal = display_pred_source(db, goal, names);
        Some(format!(
            "the derived `{operation}` impl requires the type argument to satisfy `{goal}`, which {}",
            reason.description()
        ))
    })
}

fn visible_named_def<'db>(
    db: &'db dyn Db,
    env: &nameres::ModuleImportSurface<'db>,
    name: &str,
) -> Option<DefId<'db>> {
    env.types
        .get(name)
        .and_then(|resolution| def_from_resolution_named(db, resolution, name))
        .or_else(|| {
            env.item_scope
                .as_ref()
                .and_then(|scope| scope.types.get(name))
                .and_then(|entry| def_from_resolution_named(db, &entry.resolution, name))
        })
}

pub(super) fn resolved_storage_clause_source<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
) -> Option<DerivedStorageClauseSource<'db>> {
    let lookup = |name: &str| {
        local_named_def(db, module, name).or_else(|| {
            item_resolutions
                .preds
                .iter()
                .map(|entry| &entry.resolution)
                .chain(item_resolutions.types.iter().map(|entry| &entry.resolution))
                .find_map(|resolution| def_from_resolution_named(db, resolution, name))
        })
    };
    storage_clause_source_from_lookup(db, lookup)
}

fn storage_clause_source_from_lookup<'db>(
    db: &'db dyn Db,
    mut lookup: impl FnMut(&str) -> Option<DefId<'db>>,
) -> Option<DerivedStorageClauseSource<'db>> {
    let marker = lookup("StorageDeriving")?;
    let storage_size = lookup("StorageSize")?;
    let can_store = lookup("CanStore")?;
    let storage = lookup("storage")?;
    class_named(db, marker, "StorageDeriving")?;
    class_named(db, storage_size, "StorageSize")?;
    class_named(db, can_store, "CanStore")?;
    adt_named(db, storage, "storage")?;
    Some(DerivedStorageClauseSource {
        marker,
        storage_size,
        can_store,
        can_write: crate::support::sibling_class(db, can_store, "CanWrite"),
        storage,
    })
}

fn def_from_resolution_named<'db>(
    db: &'db dyn Db,
    resolution: &hir_nameres::Resolution<'db>,
    name: &str,
) -> Option<DefId<'db>> {
    match resolution {
        hir_nameres::Resolution::Def { def, .. } if def.name(db).as_deref() == Some(name) => {
            Some(*def)
        }
        _ => None,
    }
}

fn local_named_def<'db>(db: &'db dyn Db, module: Module<'db>, name: &str) -> Option<DefId<'db>> {
    module.items(db).iter().find_map(|item| match item {
        Item::ClassDef(class) if class.def_id_value(db).name(db).as_deref() == Some(name) => {
            Some(class.def_id_value(db))
        }
        Item::AdtDef(adt) if adt.def_id_value(db).name(db).as_deref() == Some(name) => {
            Some(adt.def_id_value(db))
        }
        _ => None,
    })
}

fn class_named<'db>(db: &'db dyn Db, def: DefId<'db>, name: &str) -> Option<()> {
    (def.name(db).as_deref() == Some(name) && matches!(def.kind(db), hir::anchor::DefKind::Class))
        .then_some(())
}

fn adt_named<'db>(db: &'db dyn Db, def: DefId<'db>, name: &str) -> Option<()> {
    (def.name(db).as_deref() == Some(name) && matches!(def.kind(db), hir::anchor::DefKind::Adt))
        .then_some(())
}

/// Adds the size clause and candidates for the available storage traits.
pub(super) fn push_derived_storage_clauses<'db>(
    db: &'db dyn Db,
    clauses: &mut Vec<ProgramClause<'db>>,
    info: &AdtDeriveInfo<'db>,
    plan: &DerivedGenericPlan<'db>,
    source: DerivedStorageClauseSource<'db>,
) {
    let adt = info.adt.def_id_value(db);
    // A recursive representation has no bounded slot footprint. Treat this
    // as a per-type skip rather than a derivation-time error.
    if ty_mentions_adt(db, plan.rep, adt) {
        return;
    }

    let params = info
        .adt
        .ty_param_elems(db)
        .iter()
        .enumerate()
        .map(|(index, _)| Ty::bound(db, index as u32))
        .collect::<Vec<_>>();
    let main = Ty::named(
        db,
        TyCtor::User(crate::UserTyCtor {
            def: adt,
            kind: crate::UserTyCtorKind::Adt,
        }),
        params.clone(),
    );

    clauses.push(ProgramClause {
        binder_count: info.type_vars.len() as u32,
        head: Pred::in_class(db, ClassId::User(source.storage_size), main, Vec::new()),
        conditions: params
            .iter()
            .map(|param| Pred::in_class(db, ClassId::User(source.storage_size), *param, Vec::new()))
            .collect(),
        origin: ClauseOrigin::Derived(DerivedClauseKind::StorageSize { adt }),
    });

    let storage_ty = |stored| {
        Ty::named(
            db,
            TyCtor::User(crate::UserTyCtor {
                def: source.storage,
                kind: crate::UserTyCtorKind::Adt,
            }),
            vec![stored],
        )
    };
    let storage_size = source.storage_size;
    let mut add_access = |class, kind| {
        let mut conditions = Vec::with_capacity(params.len() * 2);
        conditions.extend(params.iter().map(|param| {
            Pred::in_class(db, ClassId::User(class), storage_ty(*param), vec![*param])
        }));
        conditions.extend(params.iter().map(|param| {
            Pred::in_class(db, ClassId::User(source.storage_size), *param, Vec::new())
        }));
        clauses.push(ProgramClause {
            binder_count: info.type_vars.len() as u32,
            head: Pred::in_class(db, ClassId::User(class), storage_ty(main), vec![main]),
            conditions,
            origin: ClauseOrigin::Derived(kind),
        });
    };
    add_access(
        source.can_store,
        DerivedClauseKind::CanStore { adt, storage_size },
    );
    if let Some(can_write) = source.can_write {
        add_access(can_write, DerivedClauseKind::CanWrite { adt, storage_size });
    }
}

fn ty_mentions_adt<'db>(db: &'db dyn Db, ty: Ty<'db>, needle: DefId<'db>) -> bool {
    match ty.kind(db) {
        TyKind::Named { ctor, args } => {
            matches!(
                ctor,
                TyCtor::User(crate::UserTyCtor {
                    def,
                    kind: crate::UserTyCtorKind::Adt,
                }) if *def == needle
            ) || args.iter().any(|arg| ty_mentions_adt(db, *arg, needle))
        }
        TyKind::Function { params, ret } => {
            params
                .iter()
                .any(|param| ty_mentions_adt(db, *param, needle))
                || ty_mentions_adt(db, *ret, needle)
        }
        TyKind::Tuple(elems) => elems.iter().any(|elem| ty_mentions_adt(db, *elem, needle)),
        TyKind::Comptime(inner) => ty_mentions_adt(db, *inner, needle),
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) => false,
    }
}
