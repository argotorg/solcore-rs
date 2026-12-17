pub(super) use hir_nameres::{ident_text, type_var_bindings};

use super::*;
pub(super) use crate::support::module_for_def_via_tree as module_for_def;

/// A derivation is enabled by a visible std trait. Imported bindings can be
/// renamed, qualified or re-exported, so only the resolved definition matters.
pub(super) fn visible_std_class<'db>(
    db: &'db dyn Db,
    env: &nameres::ModuleImportSurface<'db>,
    module: &str,
    name: &str,
) -> Option<DefId<'db>> {
    env.types
        .values()
        .chain(
            env.item_scope
                .iter()
                .filter_map(|scope| scope.types.get(name).map(|entry| &entry.resolution)),
        )
        .find_map(|resolution| std_class_from_resolution(db, resolution, module, name))
}

pub(super) fn std_class_from_resolution<'db>(
    db: &'db dyn Db,
    resolution: &hir_nameres::Resolution<'db>,
    module: &str,
    name: &str,
) -> Option<DefId<'db>> {
    match resolution {
        hir_nameres::Resolution::Def {
            def,
            kind: hir_nameres::DefResolutionKind::Class,
        } if crate::support::is_canonical_std_module_def_named(db, *def, module, name) => {
            Some(*def)
        }
        _ => None,
    }
}

pub(super) fn visible_class_modules<'db>(
    db: &'db dyn Db,
    env: &nameres::ModuleImportSurface<'db>,
) -> Vec<ModuleId<'db>> {
    env.types
        .values()
        .filter_map(|resolution| match resolution {
            hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Class,
            } => module_for_def(db, *def),
            _ => None,
        })
        .collect()
}

#[salsa::tracked(returns(as_ref))]
pub(super) fn scope_resolution_for_module_id<'db>(
    db: &'db dyn Db,
    module: ModuleId<'db>,
) -> Option<(
    hir_nameres::ItemScopeFacts<'db>,
    hir_nameres::ItemResolutionFacts<'db>,
)> {
    let env = nameres::module_import_surface(db, module);
    let scope = env.item_scope.clone()?;
    let item_resolutions =
        hir_nameres::resolve_item_type_facts_with_imports(db, scope.module, &scope, &env);
    Some((scope, item_resolutions))
}

pub(super) fn unique_modules<'db>(
    values: impl IntoIterator<Item = ModuleId<'db>>,
) -> Vec<ModuleId<'db>> {
    let mut seen = FxHashSet::default();
    let mut result = Vec::new();
    for value in values {
        if seen.insert(value) {
            result.push(value);
        }
    }
    result
}

pub(super) fn unique_preds<'db>(values: impl IntoIterator<Item = Pred<'db>>) -> Vec<Pred<'db>> {
    let mut seen = FxHashSet::default();
    let mut result = Vec::new();
    for value in values {
        if seen.insert(value) {
            result.push(value);
        }
    }
    result
}
