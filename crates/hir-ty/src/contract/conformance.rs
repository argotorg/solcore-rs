//! The conformance check of `contract C satisfies I`.
//!
//! `satisfies` adds no code. It asks the compiler to check that, for each
//! function of each named interface, the contract has a `public` function with
//! the same name and the same ABI signature: the same ABI parameter types and
//! the same ABI result types. Parameter names do not matter, and the contract
//! may have other functions. Comparing ABI types rather than Core types
//! matches what a caller observes: a handle and an `address` are both encoded
//! as an `address`.

use hir::{
    anchor::DefId,
    ast::{
        function::FuncParam,
        item::{ClassDef, ContractDef, ContractItem, FuncKind, Item, Module},
    },
    diag::{Diagnostic, DiagnosticCode},
    nameres as hir_nameres,
    span::{Span, Spanned},
};
use parser::parse_file_to_hir;
use rustc_hash::FxHashMap;

use super::{
    abi::{AbiShape, abi_shape, contract_diag_unsupported_abi_type},
    dispatch::visible_abi_adt_evidence,
    helpers::{
        function_type_vars, ident_text, lower_normalized_function, lower_result_items,
        resolve_contract_item_types, type_var_bindings,
    },
};
use crate::{AliasNormalizer, BinderEnv, Db, TypeLowering};

/// Returns the conformance diagnostics of one contract's `satisfies` clause.
pub(super) fn contract_conformance_diagnostics<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    contract: ContractDef<'db>,
) -> Vec<Diagnostic> {
    let interfaces = contract.satisfies(db);
    if interfaces.is_empty() {
        return Vec::new();
    }
    let item_resolutions = resolve_contract_item_types(db, module);
    let functions = contract_functions(db, module, item_resolutions, contract);
    let contract_name = ident_text(db, &contract.name_elem(db));
    let mut diagnostics = Vec::new();
    for resolution in item_resolutions
        .satisfies
        .iter()
        .filter(|resolution| resolution.contract == contract.def_id_value(db))
    {
        let Some(interface) = interfaces.get(resolution.index as usize) else {
            continue;
        };
        let interface_name = ident_text(db, interface);
        let interface_span = interface.span(db);
        match resolution.resolution {
            hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Interface,
            } => {
                let Some(class) = interface_class(db, def) else {
                    continue;
                };
                for required in interface_functions(db, class) {
                    if let Some(diagnostic) = check_function(
                        db,
                        &contract_name,
                        &interface_name,
                        interface_span,
                        &required,
                        &functions,
                    ) {
                        diagnostics.push(diagnostic);
                    }
                }
            }
            hir_nameres::Resolution::Def {
                kind: hir_nameres::DefResolutionKind::Class,
                ..
            }
            | hir_nameres::Resolution::Builtin(hir_nameres::BuiltinKind::Class(_)) => {
                diagnostics.push(
                    Diagnostic::error(format!("`{interface_name}` is a trait, not an interface"))
                        .with_code(DiagnosticCode::TYPECK_SATISFIES_NOT_INTERFACE)
                        .with_primary_label(db, interface_span, Some("expected an interface"))
                        .with_help(
                            "a contract satisfies an interface; a trait is implemented with `impl`",
                        ),
                );
            }
            // Name resolution has reported a name that is not a trait.
            _ => {}
        }
    }
    diagnostics
}

/// One function of an interface, spelled for callers, or the type that has no
/// ABI spelling.
struct RequiredFunction {
    name: String,
    shape: Result<AbiShape, String>,
}

/// One function of the contract, with its ABI shape when it has one.
struct ContractFunction<'db> {
    span: Span<'db>,
    public: bool,
    shape: Option<AbiShape>,
}

fn contract_functions<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    item_resolutions: &hir_nameres::ItemResolutionFacts<'db>,
    contract: ContractDef<'db>,
) -> FxHashMap<String, ContractFunction<'db>> {
    let abi_evidence = visible_abi_adt_evidence(db, module);
    let contract_type_vars =
        type_var_bindings(contract.def_id_value(db), contract.ty_param_elems(db));
    let mut functions = FxHashMap::default();
    for item in contract.items(db) {
        let ContractItem::FunctionDef(function) = *item else {
            continue;
        };
        if function.kind(db) != FuncKind::Function {
            continue;
        }
        let sig = function.sig(db);
        let name = ident_text(db, &sig.name);
        let public = sig.public.is_some();
        // An unsupported ABI type in a public function is already reported by
        // the dispatch surface, so such a function only fails to conform.
        let shape = public
            .then(|| {
                let type_vars =
                    function_type_vars(db, &contract_type_vars, function.def_id_value(db), sig);
                let lowered = lower_normalized_function(
                    db,
                    module,
                    item_resolutions,
                    contract.def_id_value(db),
                    function,
                    &type_vars,
                );
                let results = lower_result_items(db, module, item_resolutions, sig.ret, &type_vars);
                abi_shape(db, &name, &lowered.params, &results, &abi_evidence).ok()
            })
            .flatten();
        functions.entry(name).or_insert(ContractFunction {
            span: sig.span,
            public,
            shape,
        });
    }
    functions
}

fn interface_class<'db>(db: &'db dyn Db, def: DefId<'db>) -> Option<ClassDef<'db>> {
    let module = parse_file_to_hir(db, def.file(db)).module(db);
    module.items(db).iter().find_map(|item| match item {
        Item::ClassDef(class) if class.def_id_value(db) == def => Some(*class),
        _ => None,
    })
}

/// The interface's functions, lowered in the interface's own module. The
/// first parameter of each class method is the receiver, which is not part of
/// the external function.
fn interface_functions<'db>(db: &'db dyn Db, class: ClassDef<'db>) -> Vec<RequiredFunction> {
    let module = parse_file_to_hir(db, class.def_id_value(db).file(db)).module(db);
    let item_resolutions = resolve_contract_item_types(db, module);
    let abi_evidence = visible_abi_adt_evidence(db, module);
    let type_vars = type_var_bindings(class.def_id_value(db), class.type_var_elems(db));
    let lowerer = TypeLowering::from_item_resolutions(
        db,
        item_resolutions,
        BinderEnv::from_type_vars(&type_vars),
    );
    let mut normalizer = AliasNormalizer::new(db, module, item_resolutions);
    class
        .methods(db)
        .iter()
        .map(|method| {
            let name = ident_text(db, &method.name);
            let params = method.params.atom()[1..]
                .iter()
                .filter_map(|param| match param {
                    FuncParam::Typed { ty, .. } => {
                        Some(normalizer.normalize_ty(lowerer.lower_type(*ty)))
                    }
                    FuncParam::Untyped { .. } | FuncParam::Error { .. } => None,
                })
                .collect::<Vec<_>>();
            let results = lower_result_items(db, module, item_resolutions, method.ret, &type_vars);
            let shape = abi_shape(db, &name, &params, &results, &abi_evidence);
            RequiredFunction { name, shape }
        })
        .collect()
}

fn check_function<'db>(
    db: &'db dyn Db,
    contract: &str,
    interface: &str,
    interface_span: Span<'db>,
    required: &RequiredFunction,
    functions: &FxHashMap<String, ContractFunction<'db>>,
) -> Option<Diagnostic> {
    let required_shape = match &required.shape {
        Ok(shape) => shape,
        Err(ty) => {
            return Some(contract_diag_unsupported_abi_type(
                db,
                interface_span,
                &format!("`{interface}.{}`", required.name),
                ty,
            ));
        }
    };
    let expected = spell(required_shape);
    let Some(found) = functions.get(&required.name) else {
        return Some(
            Diagnostic::error(format!(
                "contract `{contract}` does not implement `{interface}.{}`",
                required.name
            ))
            .with_code(DiagnosticCode::TYPECK_INTERFACE_FUNCTION_MISSING)
            .with_primary_label(db, interface_span, Some("required by this interface"))
            .with_help(format!(
                "add a public function `{}` with the ABI signature `{expected}`",
                required.name
            )),
        );
    };
    if !found.public {
        return Some(
            Diagnostic::error(format!(
                "`{}` must be public to implement `{interface}.{}`",
                required.name, required.name
            ))
            .with_code(DiagnosticCode::TYPECK_INTERFACE_FUNCTION_MISSING)
            .with_primary_label(db, found.span, Some("not callable from other contracts"))
            .with_secondary_label(db, interface_span, Some("required by this interface"))
            .with_help("add `public` to the function"),
        );
    }
    let shape = found.shape.as_ref()?;
    (shape != required_shape).then(|| {
        Diagnostic::error(format!(
            "`{}` does not match `{interface}.{}`",
            required.name, required.name
        ))
        .with_code(DiagnosticCode::TYPECK_INTERFACE_SIGNATURE_MISMATCH)
        .with_primary_label(db, found.span, Some("different ABI signature"))
        .with_secondary_label(db, interface_span, Some("required by this interface"))
        .with_note(format!("expected: {expected}"))
        .with_note(format!("found: {}", spell(shape)))
    })
}

/// Spells an ABI shape as a declaration would, e.g.
/// `transfer(address,uint256) returns (bool)`.
fn spell(shape: &AbiShape) -> String {
    if shape.results.is_empty() {
        return shape.signature.clone();
    }
    format!("{} returns ({})", shape.signature, shape.results.join(","))
}
