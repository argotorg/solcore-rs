use super::derived_generic::AdtDeriveInfo;
use super::*;

#[salsa::tracked(returns(clone))]
pub fn trait_env_for_module<'db>(db: &'db dyn Db, module: ModuleId<'db>) -> TraitEnvId<'db> {
    if let Some(file) = db.module_file(module) {
        let source = parse_file_to_hir(db, file).module(db);
        let hir_module = crate::prepare_module(db, source).module(db);
        if hir_module != source {
            let env = nameres::module_env_for_hir_module(db, module, hir_module);
            if let Some(item_scope) = env.item_scope.clone() {
                let resolution =
                    hir_nameres::resolve_module_with_imports(db, hir_module, item_scope, &env);
                return trait_env_from_module_resolution_and_imports(
                    db,
                    hir_module,
                    &resolution,
                    &env.import_surface(),
                );
            }
        }
    }

    let env = nameres::module_import_surface(db, module);

    let mut modules = Vec::new();
    modules.push(module);
    modules.extend(env.instances.iter().map(|origin| origin.module));
    modules.extend(visible_class_modules(db, &env));

    let derived_generic =
        visible_generic_class(db, &env).map(|generic| DerivedGenericClauseSource {
            module,
            generic,
            abi: visible_abi_clause_source(db, &env),
            storage: visible_storage_clause_source(db, &env),
        });
    let source = ModuleTraitEnvSource {
        superclass_modules: unique_modules(modules),
        instance_origins: env.instances.clone(),
        derived_generic,
        derived_generic_imports: module,
        derived_class_modules: nameres::instance_import_modules(db, module),
    };
    TraitEnvId::new(
        db,
        BaseTraitEnvId::new(db, BaseTraitEnvSource::Module(source)),
        LocalGivensId::new(db, Vec::new()),
    )
}

/// Builds a trait environment from an already resolved HIR module.
///
/// This is primarily useful for tests and direct HIR clients that do not have a
/// logical [`ModuleId`] available.
pub fn trait_env_from_module_resolution<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    module_resolution: &hir_nameres::ModuleResolutionMap<'db>,
) -> TraitEnvId<'db> {
    let mut clause_sets = Vec::new();
    clause_sets.push(builtin_trait_clause_set(db));

    let mut superclass_builder = TraitClauseBuilder::new(db);
    superclass_builder.add_module_superclasses(module, &module_resolution.item_resolutions);
    clause_sets.push(superclass_builder.finish());

    for item in module.items(db) {
        if let Item::InstanceDef(instance) = item {
            let mut instance_builder = TraitClauseBuilder::new(db);
            instance_builder.add_instance(module, *instance, &module_resolution.item_resolutions);
            clause_sets.push(instance_builder.finish());
        }
    }
    if let Some(generic) = local_generic_class(db, module)
        .or_else(|| imported_generic_class(db, &module_resolution.item_resolutions))
    {
        let mut derived_builder = TraitClauseBuilder::new(db);
        derived_builder.add_local_derived_generic_instances(
            module,
            &module_resolution.item_resolutions,
            generic,
            resolved_abi_clause_source(db, module, &module_resolution.item_resolutions),
            resolved_storage_clause_source(db, module, &module_resolution.item_resolutions),
        );
        clause_sets.push(derived_builder.finish());
    }
    let mut imported_derived_builder = TraitClauseBuilder::new(db);
    imported_derived_builder.add_imported_derived_generic_instances(module);
    clause_sets.push(imported_derived_builder.finish());
    let mut derived_builder = TraitClauseBuilder::new(db);
    derived_builder.add_derived_class_instances(module, &module_resolution.item_resolutions);
    clause_sets.push(derived_builder.finish());
    TraitEnvId::new(
        db,
        BaseTraitEnvId::new(db, BaseTraitEnvSource::Resolved { clause_sets }),
        LocalGivensId::new(db, Vec::new()),
    )
}

/// Builds a trait environment for an already resolved HIR module with an
/// explicit imported-name surface.
pub fn trait_env_from_module_resolution_and_imports<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    module_resolution: &hir_nameres::ModuleResolutionMap<'db>,
    imports: &nameres::ModuleImportSurface<'db>,
) -> TraitEnvId<'db> {
    let module_id = imports
        .owner
        .and_then(|_| nameres::module_id_for_source_file(db, module.def_id_value(db).file(db)));
    trait_env_from_module_resolution_and_imports_impl(
        db,
        module_id,
        module,
        module_resolution,
        imports,
    )
}

fn trait_env_from_module_resolution_and_imports_impl<'db>(
    db: &'db dyn Db,
    module_id: Option<ModuleId<'db>>,
    module: Module<'db>,
    module_resolution: &hir_nameres::ModuleResolutionMap<'db>,
    imports: &nameres::ModuleImportSurface<'db>,
) -> TraitEnvId<'db> {
    let mut clause_sets = Vec::new();
    clause_sets.push(builtin_trait_clause_set(db));

    let mut superclass_builder = TraitClauseBuilder::new(db);
    superclass_builder.add_module_superclasses(module, &module_resolution.item_resolutions);
    clause_sets.push(superclass_builder.finish());
    for module in unique_modules(visible_class_modules(db, imports)) {
        clause_sets.push(module_superclass_clause_set(db, module));
    }

    let shared_local_facts = module_id
        .and_then(|module| module_instance_facts(db, module).as_ref())
        .filter(|facts| {
            facts.module == module && facts.item_resolutions == *module_resolution.item_resolutions
        });
    for item in module.items(db) {
        if let Item::InstanceDef(instance) = item {
            let mut instance_builder = TraitClauseBuilder::new(db);
            if let Some(fact) = shared_local_facts.and_then(|facts| {
                facts
                    .instances
                    .iter()
                    .find(|fact| fact.def == instance.def_id_value(db))
            }) {
                instance_builder.add_instance_fact(fact);
            } else {
                instance_builder.add_instance(
                    module,
                    *instance,
                    &module_resolution.item_resolutions,
                );
            }
            clause_sets.push(instance_builder.finish());
        }
    }
    for origin in &imports.instances {
        let mut instance_builder = TraitClauseBuilder::new(db);
        if let Some(fact) = instance_fact_for_origin(db, origin.module, origin.def_id) {
            instance_builder.add_instance_fact(fact);
        }
        clause_sets.push(instance_builder.finish());
    }

    if let Some(generic) = local_generic_class(db, module)
        .or_else(|| imported_generic_class(db, &module_resolution.item_resolutions))
        .or_else(|| visible_generic_class(db, imports))
    {
        let mut derived_builder = TraitClauseBuilder::new(db);
        derived_builder.add_local_derived_generic_instances(
            module,
            &module_resolution.item_resolutions,
            generic,
            visible_abi_clause_source(db, imports).or_else(|| {
                resolved_abi_clause_source(db, module, &module_resolution.item_resolutions)
            }),
            visible_storage_clause_source(db, imports).or_else(|| {
                resolved_storage_clause_source(db, module, &module_resolution.item_resolutions)
            }),
        );
        clause_sets.push(derived_builder.finish());
    }
    let mut imported_derived_builder = TraitClauseBuilder::new(db);
    imported_derived_builder.add_imported_derived_generic_instances(module);
    clause_sets.push(imported_derived_builder.finish());
    let mut derived_builder = TraitClauseBuilder::new(db);
    derived_builder.add_derived_class_instances(module, &module_resolution.item_resolutions);
    clause_sets.push(derived_builder.finish());
    if let Some(module_id) = module_id {
        for imported in nameres::instance_import_modules_for_hir_module(db, module_id, module) {
            if imported != module_id {
                clause_sets.push(derived_class_clause_set(db, imported));
            }
        }
    }
    TraitEnvId::new(
        db,
        BaseTraitEnvId::new(db, BaseTraitEnvSource::Resolved { clause_sets }),
        LocalGivensId::new(db, Vec::new()),
    )
}

/// Extends an existing trait environment with local given predicates.
pub fn trait_env_with_givens<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    givens: Vec<Pred<'db>>,
) -> TraitEnvId<'db> {
    let mut local_givens = env.local_givens(db).clone();
    local_givens.extend(givens);
    TraitEnvId::new(
        db,
        env.base(db),
        LocalGivensId::new(db, unique_preds(local_givens)),
    )
}

/// Instantiates the declared direct superclasses of a class predicate without
/// selecting any instances. Method-body assumptions and executable dictionary
/// capture must agree on this same superclass surface.
#[salsa::tracked(returns(clone))]
pub fn direct_superclass_predicates<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
    predicate: Pred<'db>,
) -> Vec<Pred<'db>> {
    let PredKind::InClass {
        class: ClassId::User(class),
        ..
    } = predicate.kind(db)
    else {
        return Vec::new();
    };
    let clause_sets = match base.source(db) {
        BaseTraitEnvSource::Module(source) => source
            .superclass_modules
            .iter()
            .map(|module| module_superclass_clause_set(db, *module))
            .collect::<Vec<_>>(),
        BaseTraitEnvSource::Resolved { clause_sets } => clause_sets.clone(),
        BaseTraitEnvSource::StorageDerivation { clauses } => vec![*clauses],
    };
    unique_preds(superclass_slots(db, *class, predicate, &clause_sets))
}

/// The trait declaration's slots, including slots that coincide at this head.
/// Dictionary solving can deduplicate its goals; a serialized trait cannot.
pub fn declared_superclass_predicates<'db>(
    db: &'db dyn Db,
    predicate: Pred<'db>,
) -> Option<Vec<Pred<'db>>> {
    let PredKind::InClass {
        class: ClassId::User(class),
        ..
    } = predicate.kind(db)
    else {
        return Some(Vec::new());
    };
    let module = nameres::module_id_for_source_file(db, class.file(db))?;
    Some(superclass_slots(
        db,
        *class,
        predicate,
        &[module_superclass_clause_set(db, module)],
    ))
}

fn superclass_slots<'db>(
    db: &'db dyn Db,
    class: DefId<'db>,
    predicate: Pred<'db>,
    clause_sets: &[TraitClauseSetId<'db>],
) -> Vec<Pred<'db>> {
    let mut predicates = Vec::new();
    for clause in clause_sets.iter().flat_map(|set| set.clauses(db)) {
        if clause.origin != ClauseOrigin::Superclass(class) {
            continue;
        }
        let [child] = clause.conditions.as_slice() else {
            continue;
        };
        // The solver clause projects Parent from Child. Reverse its shape only
        // to instantiate Parent with Child's type arguments; no solving occurs.
        let projection = ProgramClause {
            binder_count: clause.binder_count,
            head: *child,
            conditions: vec![clause.head],
            origin: ClauseOrigin::Builtin,
        };
        if let Some(parents) = clause_conditions_for_goal(db, &projection, predicate) {
            predicates.extend(parents);
        }
    }
    predicates
}

pub(super) fn base_trait_env_clauses<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
) -> &'db Vec<ProgramClause<'db>> {
    if let BaseTraitEnvSource::StorageDerivation { clauses } = base.source(db) {
        return clauses.clauses(db);
    }
    &resolved_trait_clauses(db, base).clauses
}

#[derive(Debug, Clone, PartialEq, Eq, salsa::SalsaValue)]
pub(super) struct ResolvedTraitClauses<'db> {
    pub(super) clauses: Vec<ProgramClause<'db>>,
    pub(super) rejected: Vec<derived_storage::RejectedAccess<'db>>,
}

/// Keep the failed definition-side goals alongside the accepted clauses.
/// A diagnostic at a use cannot reproduce the proof in the caller's scope.
#[salsa::tracked(returns(ref))]
pub(super) fn resolved_trait_clauses<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
) -> ResolvedTraitClauses<'db> {
    let mut clauses = trait_env_candidates(db, base);
    let rejected = derived_storage::retain_buildable_storage_access(db, base, &mut clauses);
    ResolvedTraitClauses { clauses, rejected }
}

/// Resolve the generated bodies without asking for the finished environment
/// whose storage clauses those proofs determine.
pub(super) fn storage_derivation_base<'db>(
    db: &'db dyn Db,
    owner: &[ProgramClause<'db>],
    available: &FxHashMap<DerivedClauseKind<'db>, usize>,
) -> BaseTraitEnvId<'db> {
    let clauses: Vec<_> = owner
        .iter()
        .filter(|clause| {
            derived_storage::access_kind(clause)
                .is_none_or(|(kind, _)| available.contains_key(&kind))
        })
        .cloned()
        .collect();
    let clauses = TraitClauseSetId::new(db, clauses);
    BaseTraitEnvId::new(db, BaseTraitEnvSource::StorageDerivation { clauses })
}

pub(super) fn trait_env_candidates<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
) -> Vec<ProgramClause<'db>> {
    match base.source(db) {
        BaseTraitEnvSource::StorageDerivation { clauses } => clauses.clauses(db).clone(),
        BaseTraitEnvSource::Module(source) => {
            let mut clauses = Vec::new();
            extend_clause_set(&mut clauses, db, builtin_trait_clause_set(db));
            for module in &source.superclass_modules {
                extend_clause_set(&mut clauses, db, module_superclass_clause_set(db, *module));
            }
            for origin in &source.instance_origins {
                if let Some(fact) = instance_fact_for_origin(db, origin.module, origin.def_id) {
                    clauses.push(fact.clause(db));
                }
            }
            if let Some(source) = source.derived_generic {
                extend_clause_set(
                    &mut clauses,
                    db,
                    derived_generic_clause_set(
                        db,
                        source.module,
                        source.generic,
                        source.abi,
                        source.storage,
                    ),
                );
            }
            extend_clause_set(
                &mut clauses,
                db,
                imported_derived_generic_clause_set(db, source.derived_generic_imports),
            );
            for module in &source.derived_class_modules {
                extend_clause_set(&mut clauses, db, derived_class_clause_set(db, *module));
            }
            clauses
        }
        BaseTraitEnvSource::Resolved { clause_sets } => {
            let mut clauses = Vec::new();
            for set in clause_sets {
                extend_clause_set(&mut clauses, db, *set);
            }
            clauses
        }
    }
}

/// Returns only the base clauses whose head belongs to `class`.
///
/// Most solver goals are class predicates. Memoizing this projection keeps the
/// enlarged imported environment from being scanned for every subgoal and
/// shares the result across solves that layer different local givens over the
/// same base environment.
#[salsa::tracked(returns(ref))]
pub(super) fn base_trait_env_class_clauses<'db>(
    db: &'db dyn Db,
    base: BaseTraitEnvId<'db>,
    class: ClassId<'db>,
) -> Vec<ProgramClause<'db>> {
    base_trait_env_clauses(db, base)
        .iter()
        .filter(|clause| {
            matches!(
                clause.head.kind(db),
                PredKind::InClass {
                    class: clause_class,
                    ..
                } if *clause_class == class
            )
        })
        .cloned()
        .collect()
}

/// The main types of the base clauses of `class` that mention no type
/// variable, in clause order and without duplicates.
///
/// These are the types an impl of `class` names outright. Generic impls,
/// superclass projections and local givens name no such type.
pub(crate) fn closed_clause_main_types<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    class: ClassId<'db>,
) -> Vec<Ty<'db>> {
    let mut types = Vec::new();
    for clause in base_trait_env_class_clauses(db, env.base(db), class) {
        let PredKind::InClass { main, .. } = clause.head.kind(db) else {
            continue;
        };
        let mut vars = FxHashSet::default();
        collect_ty_vars(db, *main, &mut vars);
        if vars.is_empty() && !ty_mentions_error(db, *main) && !types.contains(main) {
            types.push(*main);
        }
    }
    types
}

fn ty_mentions_error<'db>(db: &'db dyn Db, ty: Ty<'db>) -> bool {
    match ty.kind(db) {
        TyKind::Error | TyKind::Unknown => true,
        TyKind::BoundVar(_) => false,
        TyKind::Named { args, .. } | TyKind::Tuple(args) => {
            args.iter().any(|arg| ty_mentions_error(db, *arg))
        }
        TyKind::Function { params, ret } => {
            params.iter().any(|param| ty_mentions_error(db, *param)) || ty_mentions_error(db, *ret)
        }
        TyKind::Comptime(inner) => ty_mentions_error(db, *inner),
    }
}

fn extend_clause_set<'db>(
    clauses: &mut Vec<ProgramClause<'db>>,
    db: &'db dyn Db,
    set: TraitClauseSetId<'db>,
) {
    clauses.extend(set.clauses(db).iter().cloned());
}

#[salsa::tracked(returns(clone))]
fn builtin_trait_clause_set<'db>(db: &'db dyn Db) -> TraitClauseSetId<'db> {
    let mut builder = TraitClauseBuilder::new(db);
    builder.add_builtin_instances();
    builder.finish()
}

#[salsa::tracked(returns(clone))]
fn module_superclass_clause_set<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> TraitClauseSetId<'db> {
    let mut builder = TraitClauseBuilder::new(db);
    if let Some((scope, item_resolutions)) = scope_resolution_for_module_id(db, module) {
        builder.add_module_superclasses(scope.module, item_resolutions);
    }
    builder.finish()
}

fn instance_fact_for_origin<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
    def_id: DefId<'db>,
) -> Option<&'db InstanceFact<'db>> {
    module_instance_facts(db, module)
        .as_ref()?
        .instances
        .iter()
        .find(|fact| fact.def == def_id)
}

#[salsa::tracked(returns(clone))]
fn derived_generic_clause_set<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
    generic: DefId<'db>,
    abi: Option<DerivedAbiClauseSource<'db>>,
    storage: Option<DerivedStorageClauseSource<'db>>,
) -> TraitClauseSetId<'db> {
    let mut builder = TraitClauseBuilder::new(db);
    if let Some((scope, item_resolutions)) = scope_resolution_for_module_id(db, module) {
        builder.add_local_derived_generic_instances(
            scope.module,
            item_resolutions,
            generic,
            abi,
            storage,
        );
    }
    builder.finish()
}

#[salsa::tracked(returns(clone))]
fn imported_derived_generic_clause_set<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> TraitClauseSetId<'db> {
    let mut builder = TraitClauseBuilder::new(db);
    if let Some((scope, _)) = scope_resolution_for_module_id(db, module) {
        builder.add_imported_derived_generic_instances(scope.module);
    }
    builder.finish()
}

#[salsa::tracked(returns(clone))]
fn derived_class_clause_set<'db>(db: &'db dyn Db, module: ModuleId<'db>) -> TraitClauseSetId<'db> {
    let mut builder = TraitClauseBuilder::new(db);
    if let Some((scope, item_resolutions)) = scope_resolution_for_module_id(db, module) {
        builder.add_derived_class_instances(scope.module, item_resolutions);
    }
    builder.finish()
}

struct TraitClauseBuilder<'db> {
    db: &'db dyn Db,
    clauses: Vec<ProgramClause<'db>>,
}

impl<'db> TraitClauseBuilder<'db> {
    fn new(db: &'db dyn Db) -> Self {
        Self {
            db,
            clauses: Vec::new(),
        }
    }

    fn finish(self) -> TraitClauseSetId<'db> {
        TraitClauseSetId::new(self.db, self.clauses)
    }

    fn add_builtin_instances(&mut self) {
        let int = ClassId::Builtin(BuiltinClassId::Int);
        for ty in [Ty::word(self.db), Ty::integer(self.db)] {
            self.clauses.push(ProgramClause {
                binder_count: 0,
                head: Pred::in_class(self.db, int, ty, Vec::new()),
                conditions: Vec::new(),
                origin: ClauseOrigin::Builtin,
            });
        }
        let str_class = ClassId::Builtin(BuiltinClassId::Str);
        self.add_builtin_ground_instance(str_class, Ty::string(self.db));
        for (source_string, memory_string) in canonical_std_string_types(self.db) {
            self.add_builtin_ground_instance(str_class, source_string);
            if let Some(memory_string) = memory_string {
                self.add_builtin_ground_instance(str_class, memory_string);
            }
        }
    }

    fn add_builtin_ground_instance(&mut self, class: ClassId<'db>, ty: Ty<'db>) {
        self.clauses.push(ProgramClause {
            binder_count: 0,
            head: Pred::in_class(self.db, class, ty, Vec::new()),
            conditions: Vec::new(),
            origin: ClauseOrigin::Builtin,
        });
    }

    fn add_builtin_function_invokables(&mut self, arity: u32) {
        let invokable = ClassId::Builtin(BuiltinClassId::Invokable);
        let params = (0..arity)
            .map(|index| Ty::bound(self.db, index))
            .collect::<Vec<_>>();
        let ret = Ty::bound(self.db, arity);
        let main = Ty::function(self.db, params.clone(), ret);
        self.clauses.push(ProgramClause {
            binder_count: arity + 1,
            head: Pred::in_class(
                self.db,
                invokable,
                main,
                vec![invokable_arg_ty(self.db, params.clone()), ret],
            ),
            conditions: Vec::new(),
            origin: ClauseOrigin::Builtin,
        });
        if arity > 1 {
            self.clauses.push(ProgramClause {
                binder_count: arity + 1,
                head: Pred::in_class(
                    self.db,
                    invokable,
                    main,
                    vec![Ty::tuple(self.db, params.clone()), ret],
                ),
                conditions: Vec::new(),
                origin: ClauseOrigin::Builtin,
            });
            if arity > 2 {
                self.clauses.push(ProgramClause {
                    binder_count: arity + 1,
                    head: Pred::in_class(
                        self.db,
                        invokable,
                        main,
                        vec![nested_tuple_arg_ty(self.db, params), ret],
                    ),
                    conditions: Vec::new(),
                    origin: ClauseOrigin::Builtin,
                });
            }
        }
    }

    fn add_module_superclasses(
        &mut self,
        module: Module<'db>,
        item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    ) {
        for item in module.items(self.db) {
            if let Item::ClassDef(class) = item {
                self.add_class_superclasses(module, *class, item_resolutions);
            }
        }
    }

    fn add_class_superclasses(
        &mut self,
        module: Module<'db>,
        class: ClassDef<'db>,
        item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    ) {
        let type_vars =
            type_var_bindings(class.def_id_value(self.db), class.type_var_elems(self.db));
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        let mut normalizer = AliasNormalizer::new(self.db, module, item_resolutions);
        let class_head = normalizer.normalize_pred(lowerer.lower_pred(class.head(self.db)));
        for super_pred in class.super_preds(self.db) {
            self.clauses.push(ProgramClause {
                binder_count: type_vars.len() as u32,
                head: normalizer.normalize_pred(lowerer.lower_pred(*super_pred)),
                conditions: vec![class_head],
                origin: ClauseOrigin::Superclass(class.def_id_value(self.db)),
            });
        }
    }

    fn add_instance(
        &mut self,
        module: Module<'db>,
        instance: InstanceDef<'db>,
        item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    ) {
        let type_vars = type_var_bindings(
            instance.def_id_value(self.db),
            instance.type_var_elems(self.db),
        );
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        let mut normalizer = AliasNormalizer::new(self.db, module, item_resolutions);
        let head = normalizer.normalize_pred(lowerer.lower_pred(instance.head(self.db)));
        let conditions = instance
            .preds(self.db)
            .iter()
            .map(|pred| normalizer.normalize_pred(lowerer.lower_pred(*pred)))
            .collect();

        // Instance soundness checks are intentionally run by the module-level
        // `instance_soundness_diagnostics` query, not while building clauses.
        self.clauses.push(ProgramClause {
            binder_count: type_vars.len() as u32,
            head,
            conditions,
            origin: ClauseOrigin::instance(
                self.db,
                instance.def_id_value(self.db),
                instance.default_kw(self.db).is_some(),
            ),
        });
    }

    fn add_instance_fact(&mut self, fact: &InstanceFact<'db>) {
        self.clauses.push(fact.clause(self.db));
    }

    fn add_local_derived_generic_instances(
        &mut self,
        module: Module<'db>,
        item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
        generic: DefId<'db>,
        abi: Option<DerivedAbiClauseSource<'db>>,
        storage: Option<DerivedStorageClauseSource<'db>>,
    ) {
        for info in local_adt_infos(self.db, module) {
            let Some(plan) = derived_generic_instance_plan_with_resolutions(
                self.db,
                module,
                item_resolutions,
                &info,
                generic,
            ) else {
                continue;
            };
            self.push_derived_generic_clause(&info, &plan, generic);
            if let Some(abi) = abi {
                push_derived_abi_clauses(self.db, &mut self.clauses, &info, &plan, abi);
            }
            if let Some(storage) = storage {
                push_derived_storage_clauses(self.db, &mut self.clauses, &info, &plan, storage);
            }
        }
    }

    fn add_imported_derived_generic_instances(&mut self, module: Module<'db>) {
        let mut seen = local_adt_infos(self.db, module)
            .into_iter()
            .map(|info| info.adt.def_id_value(self.db))
            .collect::<FxHashSet<_>>();

        // Compiler-derived instances obey ordinary instance visibility: every
        // ADT in an explicitly imported module contributes its definition-side
        // evidence, irrespective of whether the first use is in a signature or
        // a function body. Re-export/reference edges intentionally do not enter
        // this module set, matching explicit instance imports.
        let Some(owner) =
            nameres::module_id_for_source_file(self.db, module.def_id_value(self.db).file(self.db))
        else {
            return;
        };
        for visible_module in
            nameres::instance_import_modules_for_hir_module(self.db, owner, module)
        {
            if visible_module == owner {
                continue;
            }
            let Some(file) = self.db.module_file(visible_module) else {
                continue;
            };
            let definition_module = parse_file_to_hir(self.db, file).module(self.db);
            let infos = local_adt_infos(self.db, definition_module)
                .into_iter()
                .filter(|info| seen.insert(info.adt.def_id_value(self.db)))
                .collect::<Vec<_>>();
            if infos.is_empty() {
                continue;
            }
            // Imported synthesized instances model the declarations that the
            // defining compilation unit would have emitted. In particular,
            // importing ABIGeneric or StorageGeneric only at the use site must
            // not retroactively enable derivation for an ADT whose own module
            // never saw the corresponding marker.
            let Some((definition_generic, definition_abi, definition_storage)) =
                derived_sources_for_definition(self.db, definition_module)
            else {
                continue;
            };

            for info in infos {
                let Some(plan) = derived_generic_instance_plan(
                    self.db,
                    definition_module,
                    info.adt,
                    definition_generic,
                ) else {
                    continue;
                };
                self.push_derived_generic_clause(&info, &plan, definition_generic);
                if let Some(abi) = definition_abi {
                    push_derived_abi_clauses(self.db, &mut self.clauses, &info, &plan, abi);
                }
                if let Some(storage) = definition_storage {
                    push_derived_storage_clauses(self.db, &mut self.clauses, &info, &plan, storage);
                }
            }
        }
    }

    fn add_derived_class_instances(
        &mut self,
        module: Module<'db>,
        item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    ) {
        for plan in derived_class_plans_with_resolutions(self.db, module, item_resolutions) {
            self.clauses.push(ProgramClause {
                binder_count: plan.binder_count,
                head: plan.head,
                conditions: plan.conditions,
                origin: ClauseOrigin::Derived(DerivedClauseKind::Class {
                    adt: plan.adt,
                    class: plan.class,
                    target_index: plan.target_index,
                }),
            });
        }
    }

    fn push_derived_generic_clause(
        &mut self,
        info: &AdtDeriveInfo<'db>,
        plan: &DerivedGenericPlan<'db>,
        generic: DefId<'db>,
    ) {
        let params = info
            .adt
            .ty_param_elems(self.db)
            .iter()
            .enumerate()
            .map(|(index, _)| Ty::bound(self.db, index as u32))
            .collect::<Vec<_>>();
        let main = Ty::named(
            self.db,
            TyCtor::User(crate::UserTyCtor {
                def: info.adt.def_id_value(self.db),
                kind: crate::UserTyCtorKind::Adt,
            }),
            params,
        );
        self.clauses.push(ProgramClause {
            binder_count: info.type_vars.len() as u32,
            head: Pred::in_class(self.db, ClassId::User(generic), main, vec![plan.rep]),
            conditions: Vec::new(),
            origin: ClauseOrigin::Derived(DerivedClauseKind::Generic {
                adt: info.adt.def_id_value(self.db),
            }),
        });
    }
}

fn derived_sources_for_definition<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
) -> Option<(
    DefId<'db>,
    Option<DerivedAbiClauseSource<'db>>,
    Option<DerivedStorageClauseSource<'db>>,
)> {
    if let Some(module_id) =
        nameres::module_id_for_source_file(db, module.def_id_value(db).file(db))
    {
        let surface = nameres::module_import_surface(db, module_id);
        if let Some(generic) = visible_generic_class(db, &surface) {
            return Some((
                generic,
                visible_abi_clause_source(db, &surface),
                visible_storage_clause_source(db, &surface),
            ));
        }
    }

    // Ad-hoc resolved modules used by unit tests do not necessarily have a
    // module-tree identity. Preserve the same definition-side rule using their
    // own item resolutions rather than the importing module's surface.
    let item_resolutions = hir_nameres::resolve_item_type_facts(db, module);
    let generic = local_generic_class(db, module)
        .or_else(|| imported_generic_class(db, &item_resolutions))?;
    let abi = resolved_abi_clause_source(db, module, &item_resolutions);
    let storage = resolved_storage_clause_source(db, module, &item_resolutions);
    Some((generic, abi, storage))
}

fn canonical_std_string_types<'db>(db: &'db dyn Db) -> Vec<(Ty<'db>, Option<Ty<'db>>)> {
    let memories = crate::support::canonical_std_adt_defs(db, "memory");
    crate::support::canonical_std_adt_defs(db, "string")
        .into_iter()
        .map(|string| {
            let source_string = Ty::named(
                db,
                TyCtor::User(crate::UserTyCtor {
                    def: string,
                    kind: crate::UserTyCtorKind::Adt,
                }),
                Vec::new(),
            );
            let memory_string = memories
                .iter()
                .copied()
                .find(|memory| memory.file(db) == string.file(db))
                .map(|memory| {
                    Ty::named(
                        db,
                        TyCtor::User(crate::UserTyCtor {
                            def: memory,
                            kind: crate::UserTyCtorKind::Adt,
                        }),
                        vec![source_string],
                    )
                });
            (source_string, memory_string)
        })
        .collect()
}

/// Instantiate the structural function-call rules at the arities present in
/// this goal, rather than imposing a maximum source-language function arity.
pub(super) fn builtin_function_invokables<'db>(
    db: &'db dyn Db,
    goal: Pred<'db>,
) -> Vec<ProgramClause<'db>> {
    let PredKind::InClass {
        class: ClassId::Builtin(BuiltinClassId::Invokable),
        main,
        ..
    } = goal.kind(db)
    else {
        return Vec::new();
    };
    let unstage = |mut ty: Ty<'db>| {
        while let TyKind::Comptime(inner) = ty.kind(db) {
            ty = *inner;
        }
        ty
    };
    // Main-type matching is one-way: a still-open function main is deferred
    // until inference determines it, rather than inferred from its arguments.
    let TyKind::Function { params, .. } = unstage(*main).kind(db) else {
        return Vec::new();
    };
    let mut builder = TraitClauseBuilder::new(db);
    if let Ok(arity) = u32::try_from(params.len()) {
        builder.add_builtin_function_invokables(arity);
    }
    builder.clauses
}

fn invokable_arg_ty<'db>(db: &'db dyn Db, params: Vec<Ty<'db>>) -> Ty<'db> {
    let mut params = params.into_iter().rev();
    let Some(last) = params.next() else {
        return Ty::unit(db);
    };
    params.fold(last, |tail, head| {
        Ty::named(
            db,
            TyCtor::Builtin(crate::BuiltinTyCtor::Pair),
            vec![head, tail],
        )
    })
}

fn nested_tuple_arg_ty<'db>(db: &'db dyn Db, params: Vec<Ty<'db>>) -> Ty<'db> {
    let mut params = params.into_iter().rev();
    let Some(last) = params.next() else {
        return Ty::unit(db);
    };
    params.fold(last, |tail, head| Ty::tuple(db, vec![head, tail]))
}
