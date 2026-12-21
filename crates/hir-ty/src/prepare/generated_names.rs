//! Check the source bindings used by the generated contract code. Keep the
//! ordinary resolver responsible for missing and ambiguous names.
use super::*;
use crate::{Ty, TyCtor, UserTyCtor, UserTyCtorKind, support::is_canonical_std_module_def_named};
use ::nameres::{ModuleDiagnostic, module_env, module_id_for_source_file, module_import_surface};
use hir::{
    diag::{Diagnostic, DiagnosticCode},
    nameres::{
        self, BodyResolutionContext, BuiltinKind, BuiltinType, DefResolutionKind, Resolution,
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, salsa::SalsaValue)]
enum Name {
    TupleValue,
    AbiTuple,
    SigString,
    MethodFields,
    MethodElement,
    Proxy,
    ProxyValue,
    Memory,
    MemoryCtor,
    Bytes,
    MemoryWordReader,
    Decode,
    String,
    Word,
    Payable,
    NonPayable,
    Method,
    Contract,
    Fallback,
    RunContract,
    Exec,
    DefaultFallback,
}
impl Name {
    fn text(self) -> &'static str {
        match self {
            Self::TupleValue => "TupleValue",
            Self::AbiTuple => "ABITuple",
            Self::SigString => "SigString",
            Self::MethodFields => "MethodFields",
            Self::MethodElement => "MethodElement",
            Self::Proxy | Self::ProxyValue => "Proxy",
            Self::Memory | Self::MemoryCtor => "memory",
            Self::Bytes => "bytes",
            Self::MemoryWordReader => "MemoryWordReader",
            Self::Decode => "abi_decode",
            Self::String => "string",
            Self::Word => "word",
            Self::Payable => "Payable",
            Self::NonPayable => "NonPayable",
            Self::Method => "Method",
            Self::Contract => "Contract",
            Self::Fallback => "Fallback",
            Self::RunContract => "RunContract",
            Self::Exec => "RunContract.exec",
            Self::DefaultFallback => "fallback_default_implementation",
        }
    }

    fn matches(self, db: &dyn Db, resolution: &Resolution<'_>) -> bool {
        let (def, module, name) = match (self, resolution) {
            (Self::Exec, Resolution::ClassMethod { class, name }) if name == "exec" => {
                (*class, "dispatch", "RunContract")
            }
            (Self::ProxyValue | Self::MemoryCtor, Resolution::Ctor { ty, index })
                if index.as_u32() == 0 =>
            {
                (*ty, "std", self.text())
            }
            (
                Self::Decode,
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Function,
                },
            ) => (*def, "std", self.text()),
            (Self::Method | Self::Contract | Self::Fallback, Resolution::Ctor { ty, index })
                if index.as_u32() == 0 =>
            {
                (*ty, "dispatch", self.text())
            }
            (
                Self::DefaultFallback,
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Function,
                },
            ) => (*def, "dispatch", self.text()),
            (Self::String, Resolution::Builtin(BuiltinKind::Type(BuiltinType::String)))
            | (Self::Word, Resolution::Builtin(BuiltinKind::Type(BuiltinType::Word))) => {
                return true;
            }
            (
                Self::SigString | Self::RunContract | Self::MethodFields | Self::MethodElement,
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Class,
                },
            ) => (*def, "dispatch", self.text()),
            (
                Self::AbiTuple
                | Self::String
                | Self::Proxy
                | Self::Memory
                | Self::Bytes
                | Self::MemoryWordReader,
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Adt,
                },
            ) => (*def, "std", self.text()),
            (
                Self::TupleValue | Self::Payable | Self::NonPayable,
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Adt,
                },
            ) => (*def, "dispatch", self.text()),
            _ => return false,
        };
        def.owner(db)
            .is_some_and(|owner| owner.kind(db) == DefKind::Module)
            && is_canonical_std_module_def_named(db, def, module, name)
    }
}

/// A reference in the same lexical context and syntactic position as the
/// generated one. In particular, callee and value lookup order differs when a
/// field and a function share a name.
fn generated_resolution<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    contract: Option<ContractDef<'db>>,
    name: Name,
) -> Option<Resolution<'db>> {
    let span = module.span(db);
    let mut b = BodyBuilder::new(db, span);
    let ty = named_ty(db, span, name.text(), Vec::new());
    let (expr, occurrence) = match name {
        Name::Method | Name::Contract | Name::Fallback | Name::MemoryCtor | Name::Decode => {
            let callee = b.ident(name.text());
            let call = b.alloc_expr(ExprKind::Call {
                callee,
                args: Vec::new(),
            });
            (call, Some(callee))
        }
        Name::DefaultFallback | Name::ProxyValue => {
            let e = b.ident(name.text());
            (e, Some(e))
        }
        Name::RunContract | Name::Exec => {
            let call = b.call_path(&["RunContract", "exec"], Vec::new());
            let ExprKind::Call { callee, .. } = b.exprs[call].kind else {
                unreachable!()
            };
            let ExprKind::Field { base, .. } = b.exprs[callee].kind else {
                unreachable!()
            };
            (
                call,
                Some(if name == Name::RunContract {
                    base
                } else {
                    callee
                }),
            )
        }
        _ => {
            let e = b.alloc_expr(ExprKind::Tuple(Vec::new()));
            (b.alloc_expr(ExprKind::TypeAnnot { expr: e, ty }), None)
        }
    };
    let stmt = b.alloc_stmt(StmtKind::Expr(expr));
    let (stmts, exprs, pats) = b.finish();
    let body = FuncBody::new(
        db,
        module.def_id_value(db),
        span,
        vec![stmt],
        stmts,
        exprs,
        pats,
    );
    let context = BodyResolutionContext {
        module,
        enclosing_contract: contract.map(|c| c.def_id_value(db)),
        params: Vec::new(),
        type_vars: contract
            .map(|c| nameres::type_var_bindings(c.def_id_value(db), c.ty_param_elems(db)))
            .unwrap_or_default(),
    };
    let map = match module_id_for_source_file(db, module.def_id_value(db).file(db)) {
        Some(id) => {
            nameres::resolve_body_with_imports(db, body, &context, &module_import_surface(db, id))
        }
        None => nameres::resolve_body(db, body, context),
    };
    match occurrence {
        Some(id) => map
            .exprs
            .into_iter()
            .find(|e| e.expr == id)
            .map(|e| e.resolution),
        None => map
            .types
            .into_iter()
            .find(|e| e.ty == ty)
            .map(|e| e.resolution),
    }
}

/// Follow a type alias to its definition. Ordinary type checking still checks
/// the actual argument and the generated adapter.
fn matches_binding<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    name: Name,
    resolution: &Resolution<'db>,
) -> bool {
    if name.matches(db, resolution) {
        return true;
    }
    if let Resolution::Def {
        def,
        kind: DefResolutionKind::TypeAlias,
    } = resolution
        && matches!(
            name,
            Name::TupleValue
                | Name::AbiTuple
                | Name::Payable
                | Name::NonPayable
                | Name::Word
                | Name::String
                | Name::Proxy
                | Name::Memory
                | Name::Bytes
                | Name::MemoryWordReader
        )
    {
        let arity = match name {
            Name::TupleValue | Name::AbiTuple | Name::Proxy | Name::Memory => 1,
            _ => 0,
        };
        let args = (0..arity).map(|i| Ty::bound(db, i)).collect::<Vec<_>>();
        let alias = Ty::named(
            db,
            TyCtor::User(UserTyCtor {
                def: *def,
                kind: UserTyCtorKind::Alias,
            }),
            args,
        );
        let normalized =
            crate::normalize_ty_aliases(db, module, resolve_contract_item_types(db, module), alias)
                .value;
        match normalized.kind(db) {
            crate::TyKind::Named {
                ctor: TyCtor::User(user),
                ..
            } if name.matches(
                db,
                &Resolution::Def {
                    def: user.def,
                    kind: DefResolutionKind::Adt,
                },
            ) =>
            {
                return true;
            }
            crate::TyKind::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Word),
                ..
            } if name == Name::Word => return true,
            crate::TyKind::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::String),
                ..
            } if name == Name::String => return true,
            _ => {}
        }
    }
    false
}

#[salsa::tracked(returns(copy))]
fn wrong_binding<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    contract: Option<ContractDef<'db>>,
    name: Name,
) -> Option<Span<'db>> {
    let resolution = generated_resolution(db, module, contract, name)?;
    if matches_binding(db, module, name, &resolution) {
        return None;
    }
    let definition = match &resolution {
        Resolution::Def { def, .. } => *def,
        Resolution::Ctor { ty, .. } => *ty,
        Resolution::ClassMethod { class, .. } => *class,
        Resolution::Module(module) => module.owner,
        Resolution::Field(field) => {
            return contract?
                .fields(db)
                .get(field.index.as_usize())
                .map(|f| f.name().span(db));
        }
        Resolution::Local(nameres::LocalBinding::TypeVar(var)) => {
            return contract?
                .ty_param_elems(db)
                .get(var.index as usize)
                .map(|n| n.span(db));
        }
        _ => return None,
    };
    // A conflicted import already has a diagnostic identifying both bindings.
    if let Some(id) = module_id_for_source_file(db, module.def_id_value(db).file(db)) {
        let import_env = module_env(db, id);
        let leaf = name.text().split('.').next()?;
        let namespace = match name {
            Name::Method
            | Name::Contract
            | Name::Fallback
            | Name::DefaultFallback
            | Name::Exec
            | Name::ProxyValue
            | Name::MemoryCtor
            | Name::Decode => nameres::Namespace::Term,
            _ => nameres::Namespace::Type,
        };
        if import_env.diagnostics.iter().any(|diagnostic| {
            matches!(diagnostic, ModuleDiagnostic::ConflictingUnqualifiedName { name, .. } if name == leaf)
        }) || import_env.item_scope.as_ref().is_some_and(|scope| {
            scope.diagnostics.iter().any(|diagnostic| {
                matches!(diagnostic, nameres::NameresDiagnostic::DuplicateDeclaration { namespace: ns, name, .. }
                    if *ns == namespace && name == leaf)
            })
        }) {return None;}
    }
    let source = parser::parse_file_to_hir(db, definition.file(db)).module(db);
    let scope = nameres::item_scope_facts(db, source);
    scope
        .types
        .iter()
        .chain(&scope.terms)
        .chain(&scope.modules)
        .chain(
            scope
                .contracts
                .iter()
                .flat_map(|c| c.types.iter().chain(&c.terms)),
        )
        .find(|entry| entry.resolution == resolution)
        .map(|entry| entry.span)
}

pub(crate) fn diagnostics<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    contract: ContractDef<'db>,
) -> Vec<Diagnostic> {
    use Name::*;
    let mut diagnostics = Vec::new();
    let mut check = |owner, span, name: Name| {
        let term = match name {
            Proxy => Some(ProxyValue),
            Memory => Some(MemoryCtor),
            _ => None,
        };
        if let Some(other) = wrong_binding(db, module, owner, name)
            .or_else(|| term.and_then(|term| wrong_binding(db, module, owner, term)))
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "generated contract code resolves `{}` to a different definition",
                    name.text()
                ))
                .with_code(DiagnosticCode::TYPECK_CONTRACT_GENERATED_NAME)
                .with_primary_label(
                    db,
                    span,
                    Some(format!("generation needs the canonical `{}`", name.text())),
                )
                .with_secondary_label(
                    db,
                    other,
                    Some("this definition is in scope"),
                ),
            );
        }
    };
    let scope = Some(contract);
    let prepared = prepare_module(db, module);
    let contract_def = contract.def_id_value(db);
    let generated = prepared.contract_dispatch_main(db, contract_def).is_some();
    let fallback = contract.items(db).iter().find_map(|i| match *i {
        ContractItem::FunctionDef(f) if f.kind(db) == FuncKind::Fallback => Some(f),
        _ => None,
    });
    let mut dispatch_sites = Vec::new();
    for item in contract.items(db) {
        let ContractItem::FunctionDef(f) = *item else {
            continue;
        };
        let sig = f.sig(db);
        let span = sig.name.span(db);
        let Some(params) = explicit_param_types(sig.params.atom()) else {
            continue;
        };
        match f.kind(db) {
            FuncKind::Constructor
                if !params.is_empty()
                    && prepared
                        .contract_deployment_main(db, contract_def)
                        .is_some() =>
            {
                for name in [Word, Proxy, Memory, Bytes, MemoryWordReader, Decode] {
                    check(scope, span, name);
                }
                let fields = wire_fields(
                    db,
                    f.def_id_value(db),
                    span,
                    &params,
                    FieldPosition::Constructor,
                );
                if fields
                    .iter()
                    .zip(&params)
                    .any(|(field, original)| field.ty != *original)
                {
                    check(scope, span, AbiTuple);
                }
            }
            FuncKind::Function
                if generated && sig.public.is_some() && ident_text(db, &sig.name) != "fallback" =>
            {
                for name in [SigString, String, MethodFields] {
                    check(None, span, name);
                }
                // Only an array contributes the literal [] to the signature, including
                // one nested in a nominal field that has no JSON components.
                if wrong_binding(db, module, None, MethodElement).is_some()
                    && crate::contract_dispatch_surface(db, module, contract)
                        .methods
                        .iter()
                        .any(|method| {
                            method.def == f.def_id_value(db) && method.signature.contains("[]")
                        })
                {
                    check(None, span, MethodElement);
                }
                check(scope, span, Method);
                if wrong_binding(db, module, scope, TupleValue).is_some() {
                    let requires_marker = |items: &[TypeRef<'db>], position| {
                        wire_fields(db, f.def_id_value(db), span, items, position).iter().any(|field| {
                            !field.conversion.is_identity() && matches!(field.ty.kind(db),
                                TypeRefKind::Named { name, .. } if ident_text(db, name) == StdAbiType::TupleValue.name())
                        })
                    };
                    if requires_marker(&params, FieldPosition::Argument)
                        || sig.ret.is_some_and(|ret| {
                            requires_marker(written_result_items(db, &ret), FieldPosition::Result)
                        })
                    {
                        check(scope, span, TupleValue);
                    }
                }
                dispatch_sites.push((span, sig.payable.is_some()));
            }
            FuncKind::Fallback if generated => dispatch_sites.push((span, sig.payable.is_some())),
            _ => {}
        }
    }
    if generated {
        if dispatch_sites.is_empty() {
            dispatch_sites.push((contract.name_elem(db).span(db), false));
        }
        for (span, payable) in dispatch_sites {
            for name in [
                Contract,
                Fallback,
                RunContract,
                Exec,
                if payable { Payable } else { NonPayable },
            ] {
                check(scope, span, name);
            }
            if fallback.is_none() {
                check(scope, span, DefaultFallback);
                if payable {
                    check(scope, span, NonPayable);
                }
            }
        }
    }
    diagnostics
}
