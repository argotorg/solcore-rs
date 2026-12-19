use hir::{
    anchor::DefId,
    ast::item::{ContractDef, ContractItem, FuncKind, Module},
    diag::{Diagnostic, DiagnosticCode},
    nameres::type_var_bindings,
    span::Spanned,
};

use parser::parse_file_to_hir;
use rustc_hash::FxHashSet;

use super::helpers::resolve_contract_item_types;
use crate::{BinderEnv, Db, TyCtor, TyKind, TypeLowering, normalize_ty_aliases};

#[derive(Debug, Default, PartialEq, Eq, salsa::SalsaValue)]
pub(crate) struct FieldInitializerPlan {
    pub fields: Vec<usize>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Selects the assignments for the constructor prefix, in field declaration order.
#[salsa::tracked(returns(ref))]
pub(crate) fn field_initializer_plan<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    contract: ContractDef<'db>,
) -> FieldInitializerPlan {
    let mut plan = FieldInitializerPlan::default();
    let fields = contract.fields(db);
    if fields.iter().all(|field| field.init().is_none()) {
        return plan;
    }
    let facts = resolve_contract_item_types(db, module);
    let vars = type_var_bindings(contract.def_id_value(db), contract.ty_param_elems(db));
    let lower = TypeLowering::from_item_resolutions(db, facts, BinderEnv::from_type_vars(&vars));
    for (index, field) in fields.iter().enumerate() {
        let Some(init) = field.init() else { continue };
        let ty = normalize_ty_aliases(db, module, facts, lower.lower_field(field).ty).value;
        if matches!(ty.kind(db), TyKind::Named { ctor: TyCtor::User(user), .. }
            if crate::support::is_canonical_std_def_named(db, user.def, "mapping"))
        {
            plan.diagnostics.push(
                Diagnostic::error("a mapping field cannot have an initializer")
                    .with_code(DiagnosticCode::TYPECK_MAPPING_FIELD_INITIALIZER)
                    .with_primary_label(db, init.span, Some("initializer on a mapping field"))
                    .with_secondary_label(
                        db,
                        field.ty().span(db),
                        Some("this field has mapping type"),
                    ),
            );
        } else {
            plan.fields.push(index);
        }
    }
    plan
}

/// Field names in the legacy, name-based storage IR. In a constructor prefix
/// a field is visible even if a parameter with the same name is in the frame.
/// Its references need one distinct spelling through evaluation and Hull.
#[salsa::tracked(returns(ref))]
pub fn legacy_storage_field_names<'db>(db: &'db dyn Db, def: DefId<'db>) -> Vec<String> {
    let module = parse_file_to_hir(db, def.file(db)).module(db);
    let Some(contract) = super::helpers::find_contract_by_def(db, module, def) else {
        return Vec::new();
    };
    let fields = contract.fields(db);
    let mut parameter_names = FxHashSet::default();
    if fields.iter().any(|field| field.init().is_some()) {
        for item in contract.items(db) {
            if let ContractItem::FunctionDef(function) = item
                && function.kind(db) == FuncKind::Constructor
            {
                parameter_names.extend(super::helpers::param_names(
                    db,
                    function.sig(db).params.atom(),
                ));
            }
        }
    }
    fields
        .iter()
        .map(|field| {
            let name = field.name().atom().text(db);
            if parameter_names.contains(name) {
                format!("$solcore$field${name}")
            } else {
                name.to_owned()
            }
        })
        .collect()
}
