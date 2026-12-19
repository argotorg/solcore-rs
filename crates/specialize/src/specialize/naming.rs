pub(super) use hir::nameres::{ident_text, type_var_bindings};

use super::*;

/// Specialization name: `base$word` or
/// `base$FooLword_boolJ`.
pub fn specialize_name<'db>(db: &'db dyn Db, base: &str, tys: &[Ty<'db>]) -> String {
    let mut mangler = NameMangler::new();
    mangler.push_flattened_component(base);
    if !tys.is_empty() {
        mangler.push_raw("$");
        mangler.push_ty_list(db, tys);
    }
    mangler.finish()
}

pub(super) fn param_name<'db>(db: &'db dyn HirDb, param: &FuncParam<'db>) -> Option<&'db str> {
    match param {
        FuncParam::Typed { name, .. } | FuncParam::Untyped { name, .. } => {
            Some((*name.atom()).text(db))
        }
        FuncParam::Error { .. } => None,
    }
}

pub(super) fn param_names<'db>(db: &'db dyn HirDb, params: &[FuncParam<'db>]) -> Vec<String> {
    params
        .iter()
        .map(|param| param_name(db, param).unwrap_or("_").to_owned())
        .collect()
}

pub(crate) fn display_backend_ty<'db>(db: &'db dyn Db, ty: Ty<'db>) -> String {
    match ty.kind(db) {
        TyKind::Error => "<error>".to_owned(),
        TyKind::Unknown | TyKind::BoundVar(_) => "_".to_owned(),
        TyKind::Named { ctor, args } => {
            let name = match ctor {
                TyCtor::Builtin(ctor) => ctor.name().to_owned(),
                TyCtor::User(user) => user.def.name(db).unwrap_or_else(|| user.kind.to_string()),
            };
            if args.is_empty() {
                name
            } else {
                format!(
                    "{name}({})",
                    args.iter()
                        .map(|arg| display_backend_ty(db, *arg))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        TyKind::Function { params, ret } => {
            let params = params
                .iter()
                .map(|param| display_backend_ty(db, *param))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({params}) -> {}", display_backend_ty(db, *ret))
        }
        TyKind::Tuple(elems) if elems.is_empty() => "()".to_owned(),
        TyKind::Tuple(elems) => format!(
            "({})",
            elems
                .iter()
                .map(|elem| display_backend_ty(db, *elem))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TyKind::Comptime(inner) => format!("comptime {}", display_backend_ty(db, *inner)),
    }
}

pub(super) fn param_comptime(param: &FuncParam<'_>) -> bool {
    match param {
        FuncParam::Typed { comptime, .. } | FuncParam::Untyped { comptime, .. } => {
            comptime.is_some()
        }
        FuncParam::Error { .. } => false,
    }
}

pub(super) fn body_map_contains<'db>(
    map: &hir_nameres::BodyResolutionMap<'db>,
    body: FuncBody<'db>,
) -> bool {
    map.exprs.iter().any(|entry| entry.body == body)
        || map.pats.iter().any(|entry| entry.body == body)
        || map.stmt_bindings.iter().any(|entry| entry.body == body)
}

pub(super) fn collect_body_order<'db>(
    db: &'db dyn HirDb,
    item: Item<'db>,
    bodies: &mut Vec<FuncBody<'db>>,
) {
    match item {
        Item::FunctionDef(function) => {
            if let Some(body) = function.body(db) {
                bodies.push(body);
            }
        }
        Item::InstanceDef(instance) => {
            for method in instance.methods(db) {
                if let Some(body) = method.body(db) {
                    bodies.push(body);
                }
            }
        }
        Item::ContractDef(contract) => {
            for item in contract.items(db) {
                if let ContractItem::FunctionDef(function) = *item
                    && let Some(body) = function.body(db)
                {
                    bodies.push(body);
                }
            }
        }
        Item::TypeAlias(_)
        | Item::AdtDef(_)
        | Item::ClassDef(_)
        | Item::Import(_)
        | Item::Export(_)
        | Item::Pragma(_)
        | Item::Error { .. } => {}
    }
}

pub(super) fn reachable_modules<'db>(db: &'db dyn Db, entry: Module<'db>) -> Vec<Module<'db>> {
    let Some(entry_id) = module_id_for_source_file(db, entry.def_id_value(db).file(db)) else {
        return vec![entry];
    };
    let graph = resolve_reachable_full(db, entry_id);
    let mut modules = vec![entry];
    modules.extend(
        graph
            .modules
            .into_iter()
            .filter(|module| *module != entry_id)
            .filter_map(|module| {
                db.module_file(module).map(|file| {
                    let source = parse_file_to_hir(db, file).module(db);
                    prepare_module(db, source).module(db)
                })
            }),
    );
    modules
}

pub(super) fn specialization_trait_env<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    resolution: &hir_nameres::ModuleResolutionMap<'db>,
) -> hir_ty::TraitEnvId<'db> {
    if let Some(module_id) = module_id_for_source_file(db, module.def_id_value(db).file(db)) {
        let env = nameres::module_env_for_hir_module(db, module_id, module);
        return trait_env_from_module_resolution_and_imports(
            db,
            module,
            resolution,
            &env.import_surface(),
        );
    }
    trait_env_from_module_resolution(db, module, resolution)
}

pub(super) fn module_id_for_source_file<'db>(
    db: &'db dyn Db,
    file: SourceFile,
) -> Option<ModuleId<'db>> {
    nameres::module_id_for_source_file(db, file)
}

pub(super) fn resolve_specialize_module<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
) -> hir_nameres::ModuleResolutionMap<'db> {
    let Some(module_id) = module_id_for_source_file(db, module.def_id_value(db).file(db)) else {
        return hir_nameres::resolve_module(db, module);
    };
    let env = nameres::module_env_for_hir_module(db, module_id, module);
    let Some(item_scope) = env.item_scope.clone() else {
        return hir_nameres::resolve_module(db, module);
    };
    hir_nameres::resolve_module_with_imports_and_policy(
        db,
        module,
        item_scope,
        &env,
        hir_nameres::NameresDiagnosticPolicy::Emit,
    )
}

pub(super) fn mono_abi_params(params: Vec<AbiParam>) -> Vec<MonoAbiParam> {
    params
        .into_iter()
        .map(|param| MonoAbiParam {
            name: param.name,
            ty: param.ty,
            components: mono_abi_params(param.components),
        })
        .collect()
}

pub(super) fn function_param_ty<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    index: usize,
) -> Option<Ty<'db>> {
    match ty.kind(db) {
        TyKind::Function { params, .. } => params.get(index).copied(),
        TyKind::Comptime(inner) => function_param_ty(db, *inner, index),
        _ => None,
    }
}

pub(super) fn function_ret_ty<'db>(db: &'db dyn Db, ty: Ty<'db>) -> Option<Ty<'db>> {
    match ty.kind(db) {
        TyKind::Function { ret, .. } => Some(*ret),
        TyKind::Comptime(inner) => function_ret_ty(db, *inner),
        _ => None,
    }
}

pub(super) fn def_owner_path<'db>(db: &'db dyn HirDb, def: DefId<'db>) -> Vec<String> {
    let mut out = Vec::new();
    let mut owner = def.owner(db);
    while let Some(current) = owner {
        if let Some(name) = current.name(db) {
            out.push(name);
        } else if current.owner(db).is_none() {
            out.push(source_file_stem(current.file(db).url(db).path()));
        }
        owner = current.owner(db);
    }
    out.reverse();
    if out.is_empty() {
        out.push(source_file_stem(def.file(db).url(db).path()));
    }
    out
}

fn source_file_stem(path: &str) -> String {
    let file = path.rsplit('/').next().unwrap_or(path);
    file.rsplit_once('.')
        .map(|(stem, _)| stem)
        .unwrap_or(file)
        .to_owned()
}

pub(super) fn def_hash_suffix<'db>(db: &'db dyn Db, def: DefId<'db>) -> String {
    let mut hasher = DefaultHasher::new();
    hash_def_id(db, def, &mut hasher);
    format!("d{:08x}", (hasher.finish() & 0xffff_ffff) as u32)
}

/// Returns a source-stable fingerprint for a proof tree.
///
/// Salsa intern ids are intentionally not hashed directly: user definitions
/// are identified by their source identity, and types and predicates are
/// traversed structurally. This keeps generated symbol names independent of
/// query evaluation order.
pub(super) fn evidence_hash_suffix<'db>(db: &'db dyn Db, evidence: &[Evidence<'db>]) -> String {
    let mut hasher = DefaultHasher::new();
    evidence.len().hash(&mut hasher);
    for evidence in evidence {
        hash_evidence(db, evidence, &mut hasher);
    }
    format!("p{:016x}", hasher.finish())
}

fn hash_evidence<'db>(db: &'db dyn Db, evidence: &Evidence<'db>, state: &mut DefaultHasher) {
    match evidence {
        Evidence::Instance {
            instance,
            args,
            sub_evidence,
            superclasses,
        } => {
            0u8.hash(state);
            hash_def_id(db, *instance, state);
            hash_tys(db, args, state);
            sub_evidence.len().hash(state);
            for evidence in sub_evidence {
                hash_evidence(db, evidence, state);
            }
            hash_superclasses(db, superclasses, state);
        }
        Evidence::Builtin { pred } => {
            1u8.hash(state);
            hash_pred(db, *pred, state);
        }
        Evidence::Unavailable {
            pred,
            failure,
            source,
        } => {
            5u8.hash(state);
            hash_pred(db, *pred, state);
            failure.hash(state);
            hash_evidence(db, source, state);
        }
        Evidence::Superclass { class, pred, child } => {
            2u8.hash(state);
            hash_def_id(db, *class, state);
            hash_pred(db, *pred, state);
            hash_evidence(db, child, state);
        }
        Evidence::Derived {
            kind,
            pred,
            sub_evidence,
            superclasses,
        } => {
            3u8.hash(state);
            hash_derived_kind(db, kind, state);
            hash_pred(db, *pred, state);
            sub_evidence.len().hash(state);
            for evidence in sub_evidence {
                hash_evidence(db, evidence, state);
            }
            hash_superclasses(db, superclasses, state);
        }
    }
}

fn hash_superclasses<'db>(
    db: &'db dyn Db,
    superclasses: &[(Pred<'db>, dictionary::SuperclassRecipe<'db>)],
    state: &mut DefaultHasher,
) {
    if !superclasses.is_empty() {
        4u8.hash(state);
        superclasses.len().hash(state);
        for (pred, recipe) in superclasses {
            hash_pred(db, *pred, state);
            hash_def_id(db, recipe.module.def_id_value(db), state);
            match &recipe.selection {
                Ok(proof) => {
                    0u8.hash(state);
                    hash_logical_evidence(db, proof, state);
                }
                Err(failure) => {
                    1u8.hash(state);
                    failure.hash(state);
                }
            }
            recipe.prerequisites.len().hash(state);
            for (given, position) in &recipe.prerequisites {
                hash_pred(db, *given, state);
                position.hash(state);
            }
            recipe.bindings.len().hash(state);
            for (given, evidence) in &recipe.bindings {
                hash_pred(db, *given, state);
                hash_evidence(db, evidence, state);
            }
        }
    }
}

fn hash_logical_evidence<'db>(
    db: &'db dyn Db,
    proof: &LogicalEvidence<'db>,
    state: &mut DefaultHasher,
) {
    match proof {
        LogicalEvidence::Instance {
            instance,
            args,
            sub_evidence,
        } => {
            0u8.hash(state);
            hash_def_id(db, *instance, state);
            hash_tys(db, args, state);
            sub_evidence.len().hash(state);
            for proof in sub_evidence {
                hash_logical_evidence(db, proof, state);
            }
        }
        LogicalEvidence::Builtin { pred } => {
            1u8.hash(state);
            hash_pred(db, *pred, state);
        }
        LogicalEvidence::Superclass { class, pred, child } => {
            2u8.hash(state);
            hash_def_id(db, *class, state);
            hash_pred(db, *pred, state);
            hash_logical_evidence(db, child, state);
        }
        LogicalEvidence::Derived {
            kind,
            pred,
            sub_evidence,
        } => {
            3u8.hash(state);
            hash_derived_kind(db, kind, state);
            hash_pred(db, *pred, state);
            sub_evidence.len().hash(state);
            for proof in sub_evidence {
                hash_logical_evidence(db, proof, state);
            }
        }
    }
}

fn hash_derived_kind<'db>(
    db: &'db dyn Db,
    kind: &DerivedClauseKind<'db>,
    state: &mut DefaultHasher,
) {
    match kind {
        DerivedClauseKind::Generic { adt } => {
            0u8.hash(state);
            hash_def_id(db, *adt, state);
        }
        DerivedClauseKind::MethodFields { adt } => {
            9u8.hash(state);
            hash_def_id(db, *adt, state);
        }
        DerivedClauseKind::AbiAttribs { adt } => {
            3u8.hash(state);
            hash_def_id(db, *adt, state);
        }
        DerivedClauseKind::AbiEncode { adt } => {
            7u8.hash(state);
            hash_def_id(db, *adt, state);
        }
        DerivedClauseKind::AbiDecode { adt, word_reader } => {
            4u8.hash(state);
            hash_def_id(db, *adt, state);
            hash_def_id(db, *word_reader, state);
        }
        DerivedClauseKind::StorageSize { adt } => {
            5u8.hash(state);
            hash_def_id(db, *adt, state);
        }
        DerivedClauseKind::CanStore { adt, storage_size } => {
            6u8.hash(state);
            hash_def_id(db, *adt, state);
            hash_def_id(db, *storage_size, state);
        }
        DerivedClauseKind::CanWrite { adt, storage_size } => {
            8u8.hash(state);
            hash_def_id(db, *adt, state);
            hash_def_id(db, *storage_size, state);
        }
        DerivedClauseKind::Class {
            adt,
            class,
            target_index,
        } => {
            1u8.hash(state);
            hash_def_id(db, *adt, state);
            hash_def_id(db, *class, state);
            target_index.hash(state);
        }
        DerivedClauseKind::Closure => 2u8.hash(state),
    }
}

fn hash_pred<'db>(db: &'db dyn Db, pred: Pred<'db>, state: &mut DefaultHasher) {
    match pred.kind(db) {
        PredKind::InClass { class, main, args } => {
            0u8.hash(state);
            match class {
                ClassId::Builtin(class) => {
                    0u8.hash(state);
                    class.hash(state);
                }
                ClassId::User(class) => {
                    1u8.hash(state);
                    hash_def_id(db, *class, state);
                }
            }
            hash_ty(db, *main, state);
            hash_tys(db, args, state);
        }
        PredKind::Eq { lhs, rhs } => {
            1u8.hash(state);
            hash_ty(db, *lhs, state);
            hash_ty(db, *rhs, state);
        }
        PredKind::Error => 2u8.hash(state),
    }
}

fn hash_tys<'db>(db: &'db dyn Db, tys: &[Ty<'db>], state: &mut DefaultHasher) {
    tys.len().hash(state);
    for ty in tys {
        hash_ty(db, *ty, state);
    }
}

fn hash_ty<'db>(db: &'db dyn Db, ty: Ty<'db>, state: &mut DefaultHasher) {
    match ty.kind(db) {
        TyKind::Error => 0u8.hash(state),
        TyKind::Unknown => 1u8.hash(state),
        TyKind::BoundVar(var) => {
            2u8.hash(state);
            var.index.hash(state);
        }
        TyKind::Named { ctor, args } => {
            3u8.hash(state);
            match ctor {
                TyCtor::Builtin(ctor) => {
                    0u8.hash(state);
                    ctor.hash(state);
                }
                TyCtor::User(user) => {
                    1u8.hash(state);
                    hash_def_id(db, user.def, state);
                    user.kind.hash(state);
                }
            }
            hash_tys(db, args, state);
        }
        TyKind::Function { params, ret } => {
            4u8.hash(state);
            hash_tys(db, params, state);
            hash_ty(db, *ret, state);
        }
        TyKind::Tuple(elems) => {
            5u8.hash(state);
            hash_tys(db, elems, state);
        }
        TyKind::Comptime(inner) => {
            6u8.hash(state);
            hash_ty(db, *inner, state);
        }
    }
}

fn hash_def_id<'db>(db: &'db dyn Db, def: DefId<'db>, state: &mut DefaultHasher) {
    hash_source_file_identity(db, def.file(db), state);
    def.kind(db).hash(state);
    contract_overlay_backend_name(db, def)
        .map(str::to_owned)
        .or_else(|| def.name(db))
        .hash(state);
    def.fingerprint(db).hash(state);
    def.disambiguator(db).as_u32().hash(state);
    if let Some(owner) = def.owner(db) {
        hash_def_id(db, owner, state);
    }
}

fn hash_source_file_identity(db: &dyn Db, file: SourceFile, state: &mut DefaultHasher) {
    if let Some(module) = module_id_for_source_file(db, file) {
        module.library(db).hash(state);
        module.logical_path(db).hash(state);
    } else {
        file.url(db).as_str().hash(state);
    }
}

pub(super) fn join_sanitized_name_components(
    components: impl IntoIterator<Item = String>,
) -> String {
    let mut mangler = NameMangler::new();
    let mut first = true;
    for component in components {
        if component.is_empty() {
            continue;
        }
        if !first {
            mangler.push_raw("_");
        }
        let component = sanitize_name_component(&component);
        mangler.push_raw(&component);
        first = false;
    }
    mangler.finish()
}

pub(super) fn sanitize_name_component(component: &str) -> String {
    let mut mangler = NameMangler::new();
    mangler.push_component(component);
    mangler.finish()
}

struct NameMangler {
    out: String,
}

impl NameMangler {
    fn new() -> Self {
        Self { out: String::new() }
    }

    fn push_raw(&mut self, raw: &str) {
        self.out.push_str(raw);
    }

    fn push_component(&mut self, component: &str) {
        self.push_component_with(component, ComponentPolicy::Identifier);
    }

    fn push_flattened_component(&mut self, component: &str) {
        self.push_component_with(component, ComponentPolicy::DottedPath);
    }

    fn push_component_with(&mut self, component: &str, policy: ComponentPolicy) {
        let start = self.out.len();
        for ch in component.chars() {
            self.out.push(policy.sanitize(ch));
        }
        if policy.empty_component_is_underscore() && self.out.len() == start {
            self.out.push('_');
        }
    }

    fn push_ty_list<'db>(&mut self, db: &'db dyn Db, tys: &[Ty<'db>]) {
        for (index, ty) in tys.iter().enumerate() {
            if index > 0 {
                self.out.push('_');
            }
            self.push_ty(db, *ty);
        }
    }

    fn push_ty<'db>(&mut self, db: &'db dyn Db, ty: Ty<'db>) {
        match ty.kind(db) {
            TyKind::Named { ctor, args } => {
                let (name, user_def) = match ctor {
                    TyCtor::Builtin(ctor) => {
                        if *ctor == BuiltinTyCtor::Unit && args.is_empty() {
                            self.out.push_str("unit");
                            return;
                        }
                        (ctor.name().to_owned(), None)
                    }
                    TyCtor::User(user) => (
                        user.def
                            .name(db)
                            .unwrap_or_else(|| format!("{:?}", user.def.kind(db))),
                        Some(user.def),
                    ),
                };
                self.push_flattened_component(&name);
                if let Some(def) = user_def {
                    self.out.push('_');
                    self.push_raw(&def_hash_suffix(db, def));
                }
                if !args.is_empty() {
                    self.out.push('L');
                    self.push_ty_list(db, args);
                    self.out.push('J');
                }
            }
            TyKind::Tuple(elems) if elems.is_empty() => self.out.push_str("unit"),
            TyKind::Tuple(elems) => {
                self.out.push_str("pairL");
                self.push_ty_list(db, elems);
                self.out.push('J');
            }
            TyKind::BoundVar(var) => {
                self.out.push('t');
                self.out.push_str(&var.index.to_string());
            }
            TyKind::Comptime(inner) => self.push_ty(db, *inner),
            TyKind::Function { params, ret } => {
                self.out.push_str("fnL");
                self.push_ty_list(db, params);
                self.out.push_str("JR");
                self.push_ty(db, *ret);
                self.out.push('J');
            }
            TyKind::Error => self.out.push_str("error"),
            TyKind::Unknown => self.out.push_str("unknown"),
        }
    }

    fn finish(self) -> String {
        self.out
    }
}

#[derive(Clone, Copy)]
enum ComponentPolicy {
    DottedPath,
    Identifier,
}

impl ComponentPolicy {
    fn sanitize(self, ch: char) -> char {
        match self {
            ComponentPolicy::DottedPath if ch == '.' => '_',
            ComponentPolicy::DottedPath => ch,
            ComponentPolicy::Identifier if ch.is_ascii_alphanumeric() || ch == '_' => ch,
            ComponentPolicy::Identifier => '_',
        }
    }

    fn empty_component_is_underscore(self) -> bool {
        matches!(self, ComponentPolicy::Identifier)
    }
}

pub(super) fn ty_is_closed<'db>(db: &'db dyn Db, ty: Ty<'db>) -> bool {
    match ty.kind(db) {
        TyKind::Error => true,
        TyKind::Unknown | TyKind::BoundVar(_) => false,
        TyKind::Named { args, .. } => args.iter().all(|arg| ty_is_closed(db, *arg)),
        TyKind::Function { params, ret } => {
            params.iter().all(|param| ty_is_closed(db, *param)) && ty_is_closed(db, *ret)
        }
        TyKind::Tuple(elems) => elems.iter().all(|elem| ty_is_closed(db, *elem)),
        TyKind::Comptime(inner) => ty_is_closed(db, *inner),
    }
}

pub(super) fn ty_node_budget_exceeded<'db>(db: &'db dyn Db, ty: Ty<'db>, limit: usize) -> bool {
    let mut remaining = limit;
    !consume_ty_node_budget(db, ty, &mut remaining)
}

fn consume_ty_node_budget<'db>(db: &'db dyn Db, ty: Ty<'db>, remaining: &mut usize) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    match ty.kind(db) {
        TyKind::Named { args, .. } => args
            .iter()
            .all(|arg| consume_ty_node_budget(db, *arg, remaining)),
        TyKind::Function { params, ret } => {
            params
                .iter()
                .all(|param| consume_ty_node_budget(db, *param, remaining))
                && consume_ty_node_budget(db, *ret, remaining)
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .all(|elem| consume_ty_node_budget(db, *elem, remaining)),
        TyKind::Comptime(inner) => consume_ty_node_budget(db, *inner, remaining),
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) => true,
    }
}

pub(super) fn pred_is_closed<'db>(db: &'db dyn Db, pred: Pred<'db>) -> bool {
    match pred.kind(db) {
        PredKind::InClass { main, args, .. } => {
            ty_is_closed(db, *main) && args.iter().all(|arg| ty_is_closed(db, *arg))
        }
        PredKind::Eq { lhs, rhs } => ty_is_closed(db, *lhs) && ty_is_closed(db, *rhs),
        PredKind::Error => true,
    }
}

pub(super) fn ty_is_builtin<'db>(db: &'db dyn Db, ty: Ty<'db>, builtin: BuiltinTyCtor) -> bool {
    matches!(
        strip_comptime_ty(db, ty).kind(db),
        TyKind::Named {
            ctor: TyCtor::Builtin(ctor),
            args,
        } if *ctor == builtin && args.is_empty()
    )
}

pub(super) fn ty_is_comptime<'db>(db: &'db dyn Db, ty: Ty<'db>) -> bool {
    matches!(ty.kind(db), TyKind::Comptime(_))
}

pub(super) fn strip_comptime_ty<'db>(db: &'db dyn Db, ty: Ty<'db>) -> Ty<'db> {
    match ty.kind(db) {
        TyKind::Comptime(inner) => strip_comptime_ty(db, *inner),
        _ => ty,
    }
}

pub(super) fn class_method_name_parts<'db>(
    db: &'db dyn HirDb,
    pred: Pred<'db>,
) -> (String, Vec<Ty<'db>>) {
    match pred.kind(db) {
        PredKind::InClass {
            class, main, args, ..
        } => {
            let class = match class {
                ClassId::Builtin(class) => class.name().to_owned(),
                ClassId::User(def) => def.name(db).unwrap_or_else(|| "Class".to_owned()),
            };
            let mut head_tys = Vec::with_capacity(args.len() + 1);
            head_tys.push(*main);
            head_tys.extend(args.iter().copied());
            (class, head_tys)
        }
        _ => ("Class".to_owned(), Vec::new()),
    }
}

pub(super) fn ctor_name<'db>(
    db: &'db dyn HirDb,
    adt: Option<AdtDef<'db>>,
    index: hir_nameres::CtorIndex,
) -> String {
    let raw_index = index.as_u32();
    let Some(adt) = adt else {
        return format!("ctor{raw_index}");
    };
    let ty = adt
        .def_id_value(db)
        .name(db)
        .unwrap_or_else(|| "Adt".to_owned());
    let ctor = adt
        .ctors(db)
        .get(index.as_usize())
        .map(|ctor| ident_text(db, &ctor.name))
        .unwrap_or_else(|| format!("ctor{raw_index}"));
    format!("{ty}_{ctor}")
}
