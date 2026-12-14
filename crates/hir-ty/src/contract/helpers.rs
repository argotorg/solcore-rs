pub(super) use hir::nameres::{ident_text, type_var_bindings};
use hir::{
    Db as HirDb,
    anchor::DefId,
    ast::{
        function::FuncParam,
        item::{ContractDef, FunctionDef, Item, Module},
        ty::{TypeRef, TypeRefKind},
    },
    nameres as hir_nameres,
    nameres::param_bindings,
};
use nameres::module_id_for_source_file;

use crate::{Db, LoweredFunction, lower_normalized_function_with_inferred_signature};

/// Public signatures preserve the written outer result list, including a singleton.
pub(crate) fn written_result_items<'a, 'db>(
    db: &'db dyn Db,
    ret: &'a TypeRef<'db>,
) -> &'a [TypeRef<'db>] {
    match ret.kind(db) {
        TypeRefKind::Tuple { elems } => elems.atom(),
        _ => std::slice::from_ref(ret),
    }
}

/// Warns of a tuple group written in the last position of a tuple, directly
/// (`(A, (B, C))`) or through an alias of a tuple (`(A, P)`), anywhere in a
/// public declaration's written items. A pair's last element is the rest of
/// its field list, so the group is the flat type `(A, B, C)` and its ABI is
/// flat; `TupleValue<(B, C)>` keeps the group.
pub(super) fn last_position_group_warnings<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    facts: &hir_nameres::ItemResolutionFacts<'db>,
    type_vars: &[hir_nameres::TypeVarBinding<'db>],
    items: &[TypeRef<'db>],
    out: &mut Vec<hir::diag::Diagnostic>,
) {
    let lower = crate::TypeLowering::from_item_resolutions(
        db,
        facts,
        crate::BinderEnv::from_type_vars(type_vars),
    );
    let mut visit = |item: TypeRef<'db>| {
        let mut stack = vec![item];
        while let Some(ty) = stack.pop() {
            match ty.kind(db) {
                TypeRefKind::Tuple { elems } => {
                    let elems = elems.atom();
                    stack.extend(elems.iter().copied());
                    if let [_, .., last] = elems.as_slice() {
                        let lowered =
                            crate::normalize_ty_aliases(db, module, facts, lower.lower_type(*last))
                                .value;
                        if super::unit_values::product_fields(db, lowered).is_some() {
                            out.push(last_position_group_warning(db, *last, lowered));
                        }
                    }
                }
                TypeRefKind::Named { args, .. } => stack.extend(args.atom().iter().copied()),
                TypeRefKind::Array { elem, .. } => stack.push(*elem),
                TypeRefKind::Comptime { inner, .. } => stack.push(*inner),
                TypeRefKind::Fn { .. }
                | TypeRefKind::Resolved { .. }
                | TypeRefKind::Error { .. } => {}
            }
        }
    };
    for item in items {
        visit(*item);
    }
}

fn last_position_group_warning<'db>(
    db: &'db dyn Db,
    group: TypeRef<'db>,
    lowered: crate::Ty<'db>,
) -> hir::diag::Diagnostic {
    use hir::span::Spanned;
    let fields = tuple_fields_source(db, lowered);
    hir::diag::Diagnostic::warning("a tuple group in the last position of a tuple is published flat")
        .with_code(hir::diag::DiagnosticCode::TYPECK_CONTRACT_FLAT_LAST_GROUP)
        .with_primary_label(db, group.span(db), Some("this group continues the outer tuple"))
        .with_note(format!(
            "a tuple's last element is the rest of its field list: the fields `{fields}` are the outer tuple's last fields, in its type and its ABI"
        ))
        .with_help(format!(
            "write `TupleValue<({fields})>` to publish the group as a nested tuple"
        ))
}

/// A product's fields in source spelling, its right spine joined by commas.
fn tuple_fields_source<'db>(db: &'db dyn Db, ty: crate::Ty<'db>) -> String {
    let show = |ty: crate::Ty<'db>| match super::unit_values::product_fields(db, ty) {
        Some(_) => format!("({})", tuple_fields_source(db, ty)),
        None => crate::display::display_ty_source(db, ty, &[]),
    };
    match super::unit_values::product_fields(db, ty) {
        Some([heads @ .., last]) => {
            let mut parts = heads.iter().map(|head| show(*head)).collect::<Vec<_>>();
            parts.push(tuple_fields_source(db, *last));
            parts.join(", ")
        }
        _ => crate::display::display_ty_source(db, ty, &[]),
    }
}

pub(super) fn lower_result_items<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    facts: &hir_nameres::ItemResolutionFacts<'db>,
    ret: Option<TypeRef<'db>>,
    type_vars: &[hir_nameres::TypeVarBinding<'db>],
) -> Vec<crate::Ty<'db>> {
    let Some(ret) = ret else { return Vec::new() };
    let lower = crate::TypeLowering::from_item_resolutions(
        db,
        facts,
        crate::BinderEnv::from_type_vars(type_vars),
    );
    written_result_items(db, &ret)
        .iter()
        .map(|&item| crate::normalize_ty_aliases(db, module, facts, lower.lower_type(item)).value)
        .collect()
}

pub(super) fn lower_normalized_function<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    enclosing_contract: DefId<'db>,
    function: FunctionDef<'db>,
    type_vars: &[hir_nameres::TypeVarBinding<'db>],
) -> LoweredFunction<'db> {
    let body_map = function.body(db).map(|body| {
        let context = hir_nameres::BodyResolutionContext {
            module,
            enclosing_contract: Some(enclosing_contract),
            params: param_bindings(function.sig(db).params.atom()),
            type_vars: type_vars.to_vec(),
        };
        hir_nameres::resolve_body(db, body, context)
    });
    lower_normalized_function_with_inferred_signature(
        db,
        module,
        item_resolutions,
        function,
        type_vars,
        body_map.as_ref(),
        None,
    )
}

#[salsa::tracked(returns(ref))]
pub(crate) fn resolve_contract_item_types<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
) -> hir_nameres::ItemResolutionFacts<'db> {
    let file = module.def_id_value(db).file(db);
    let Some(module_id) = module_id_for_source_file(db, file) else {
        return hir_nameres::resolve_item_type_facts(db, module);
    };
    let env = nameres::module_import_surface(db, module_id);
    let Some(item_scope) = env.item_scope.as_ref() else {
        return hir_nameres::resolve_item_type_facts(db, module);
    };
    hir_nameres::resolve_item_type_facts_with_imports(db, module, item_scope, &env)
}

pub(super) fn find_contract_by_def<'db>(
    db: &'db dyn HirDb,
    module: Module<'db>,
    def: DefId<'db>,
) -> Option<ContractDef<'db>> {
    module.items(db).iter().find_map(|item| match item {
        Item::ContractDef(contract) if contract.def_id_value(db) == def => Some(*contract),
        _ => None,
    })
}

pub(super) fn selector_name<'db>(db: &'db dyn HirDb, field: &hir_nameres::FieldId<'db>) -> String {
    let contract = field
        .contract
        .name(db)
        .unwrap_or_else(|| "Contract".to_owned());
    format!("{contract}_field{}_sel", field.index.as_u32())
}

pub(super) fn function_type_vars<'db>(
    db: &'db dyn HirDb,
    inherited: &[hir_nameres::TypeVarBinding<'db>],
    owner: DefId<'db>,
    sig: &hir::ast::function::FuncSig<'db>,
) -> Vec<hir_nameres::TypeVarBinding<'db>> {
    let mut vars = inherited.to_vec();
    vars.extend(type_var_bindings(owner, &sig.type_vars));
    let _ = db;
    vars
}

pub(super) fn param_names<'db>(db: &'db dyn HirDb, params: &[FuncParam<'db>]) -> Vec<String> {
    params
        .iter()
        .filter_map(|param| match param {
            FuncParam::Typed { name, .. } | FuncParam::Untyped { name, .. } => {
                Some(ident_text(db, name))
            }
            FuncParam::Error { .. } => None,
        })
        .collect()
}
