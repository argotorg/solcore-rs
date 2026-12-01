//! The places of contract fields in storage.
//!
//! A contract field is not given a slot by a table. In a module that sees std's
//! field-access classes, the slot of a field is `StorageSize.size` of the
//! right-nested product of the types of the fields declared before it, and the
//! evaluator folds that call wherever the field is accessed. This file is the one
//! home of that construction: the access sites in function bodies and the record
//! of the slot of each declared field (for debug output) build the same
//! expression through [`Driver::storage_ref_after`], so the recorded slot is the
//! value the access sites fold.

use super::*;

/// How much of std's contract-field machinery a module sees.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FieldAccessSupport {
    /// No class of it is visible: a field access stays a plain variable, and
    /// Hull gives each field the slot of its declaration index.
    None,
    /// Some classes are visible, not all: field accesses are diagnosed.
    Partial,
    /// Every class a field access needs is visible.
    Full,
}

/// The module whose view of std a contract field access is lowered by, and the
/// specialization depth it is lowered at.
#[derive(Debug, Clone, Copy)]
pub(super) struct FieldSite<'db> {
    pub(super) module: Module<'db>,
    pub(super) depth: usize,
}

/// What is recorded for the fields of one contract.
pub(super) enum FieldSlotPlan<'db> {
    /// Hull numbers the fields.
    ByDeclaration,
    /// For each declared field, the expression that gives its slot, or nothing
    /// when the slot is not available as one: a type that mentions a type
    /// parameter of the contract, or a field after one.
    Expressions(Vec<Option<MonoExpr<'db>>>),
}

impl<'db> Driver<'db> {
    pub(super) fn visible_type_resolution(
        &self,
        module: Module<'db>,
        name: &str,
    ) -> Option<hir_nameres::Resolution<'db>> {
        let file = module.def_id_value(self.db).file(self.db);
        if let Some(module_id) = module_id_for_source_file(self.db, file) {
            let surface = nameres::module_import_surface(self.db, module_id);
            if let Some(resolution) = surface
                .item_scope
                .as_ref()
                .and_then(|scope| scope.type_resolution(name))
            {
                return Some(resolution);
            }
            if let Some(resolution) = surface.types.get(name) {
                return Some(resolution.clone());
            }
        }
        self.try_module_resolution(module)
            .and_then(|resolution| resolution.item_scope.type_resolution(name))
    }

    pub(super) fn visible_term_resolution(
        &self,
        module: Module<'db>,
        name: &str,
    ) -> Option<hir_nameres::Resolution<'db>> {
        let file = module.def_id_value(self.db).file(self.db);
        if let Some(module_id) = module_id_for_source_file(self.db, file) {
            let surface = nameres::module_import_surface(self.db, module_id);
            if let Some(resolution) = surface
                .item_scope
                .as_ref()
                .and_then(|scope| scope.term_resolution(name))
            {
                return Some(resolution);
            }
            if let Some(resolution) = surface.terms.get(name) {
                return Some(resolution.clone());
            }
        }
        self.try_module_resolution(module)
            .and_then(|resolution| resolution.item_scope.term_resolution(name))
    }

    pub(super) fn visible_canonical_type_def(
        &self,
        module: Module<'db>,
        name: &str,
        expected_kind: hir_nameres::DefResolutionKind,
    ) -> Option<DefId<'db>> {
        let hir_nameres::Resolution::Def { def, kind } =
            self.visible_type_resolution(module, name)?
        else {
            return None;
        };
        if kind != expected_kind || !is_canonical_std_def_named(self.db, def, name) {
            return None;
        }
        match expected_kind {
            hir_nameres::DefResolutionKind::Adt if self.adts.contains_key(&def) => Some(def),
            hir_nameres::DefResolutionKind::Class if self.classes.contains_key(&def) => Some(def),
            _ => None,
        }
    }

    pub(super) fn visible_canonical_term_def(
        &self,
        module: Module<'db>,
        name: &str,
    ) -> Option<DefId<'db>> {
        let hir_nameres::Resolution::Def {
            def,
            kind: hir_nameres::DefResolutionKind::Function,
        } = self.visible_term_resolution(module, name)?
        else {
            return None;
        };
        (is_canonical_std_def_named(self.db, def, name) && self.functions.contains_key(&def))
            .then_some(def)
    }

    /// What of std's field-access machinery `module` sees. A contract field
    /// access in a function of the module is lowered by this answer.
    pub(super) fn field_access_support(&self, module: Module<'db>) -> FieldAccessSupport {
        use hir_nameres::DefResolutionKind::{Adt, Class};
        let sees_type = |name, kind| {
            self.visible_canonical_type_def(module, name, kind)
                .is_some()
        };
        let full = sees_type("Proxy", Adt)
            && sees_type("storage", Adt)
            && sees_type("StorageSize", Class)
            && sees_type("CanStore", Class);
        if full {
            FieldAccessSupport::Full
        } else if sees_type("Proxy", Adt)
            || sees_type("storage", Adt)
            || sees_type("StorageSize", Class)
            || sees_type("CanStore", Class)
            || sees_type("Assign", Class)
            || self
                .visible_canonical_term_def(module, "storeArrayLit")
                .is_some()
        {
            FieldAccessSupport::Partial
        } else {
            FieldAccessSupport::None
        }
    }

    pub(super) fn canonical_std_adt_ty(&self, name: &str, args: Vec<Ty<'db>>) -> Option<Ty<'db>> {
        self.adts.keys().copied().find_map(|def| {
            is_canonical_std_def_named(self.db, def, name).then(|| {
                Ty::named(
                    self.db,
                    TyCtor::User(UserTyCtor {
                        def,
                        kind: UserTyCtorKind::Adt,
                    }),
                    args.clone(),
                )
            })
        })
    }

    /// The module and the declaration of the contract `contract`.
    fn contract_declaration(
        &self,
        contract: DefId<'db>,
    ) -> Option<(Module<'db>, hir::ast::item::ContractDef<'db>)> {
        self.modules.iter().find_map(|module| {
            module.items(self.db).iter().find_map(|item| match item {
                Item::ContractDef(def) if def.def_id_value(self.db) == contract => {
                    Some((*module, *def))
                }
                _ => None,
            })
        })
    }

    /// The declared type of every field of `contract`, with its type parameters
    /// replaced through `subst` and aliases normalized.
    pub(super) fn contract_field_tys(
        &mut self,
        contract: DefId<'db>,
        subst: &TySubst<'db>,
        span: Span<'db>,
    ) -> Option<Vec<Ty<'db>>> {
        let (module, contract) = self.contract_declaration(contract)?;
        let Some(resolution) = self.try_module_resolution(module) else {
            self.push_missing_module_resolution(Some(span));
            return None;
        };
        let type_vars = type_var_bindings(
            contract.def_id_value(self.db),
            contract.ty_param_elems(self.db),
        );
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        let mut normalizer = AliasNormalizer::new(self.db, module, &resolution.item_resolutions);
        contract
            .fields(self.db)
            .iter()
            .map(|field| {
                let ty = normalizer.normalize_ty(lowerer.lower_field(field).ty);
                let ty = subst.apply_ty(self.db, ty);
                Some(normalizer.normalize_ty(ty))
            })
            .collect()
    }

    /// A call of a class method that the compiler synthesizes for a contract
    /// field, resolved against the canonical class that `module` sees. Unlike
    /// operator lowering, these calls come from the compiler-generated
    /// FieldAccess instances and must not consider unrelated reachable classes
    /// that happen to share a name.
    pub(super) fn resolved_contract_field_class_call(
        &mut self,
        site: FieldSite<'db>,
        class: &str,
        method: &str,
        args: Vec<MonoExpr<'db>>,
        result_ty: Ty<'db>,
        span: Span<'db>,
    ) -> Option<MonoExpr<'db>> {
        let class_def = self.visible_canonical_type_def(
            site.module,
            class,
            hir_nameres::DefResolutionKind::Class,
        )?;
        let callee_ty = Ty::function(
            self.db,
            args.iter().map(|arg| arg.ty.ty()).collect(),
            result_ty,
        );
        let evidence = self.solve_class_method_pred_in_module(
            class_def,
            method,
            callee_ty,
            site.module,
            Some(span),
        );
        let Some(name) = evidence.and_then(|evidence| {
            self.resolve_class_method_call(method, evidence, callee_ty, span, site.depth)
        }) else {
            self.diagnostics.push(SpecializeDiagnostic {
                kind: SpecializeDiagnosticKind::MissingEvidence {
                    context: format!("{class}.{method}"),
                },
                span: Some(span),
            });
            return None;
        };
        Some(MonoExpr {
            span,
            ty: self.mono_ty(result_ty, "contract field trait call result", span)?,
            kind: MonoExprKind::Call {
                callee: MonoId {
                    name,
                    ty: self.mono_ty(callee_ty, "contract field trait call callee", span)?,
                    span,
                },
                args,
                origin: MonoCallOrigin::ByName,
            },
        })
    }

    /// A `storage<field_ty>` reference to the slot after the storage of the
    /// `prefix` types: the `StorageSize` of their right-nested product.
    pub(super) fn storage_ref_after(
        &mut self,
        site: FieldSite<'db>,
        prefix: &[Ty<'db>],
        field_ty: Ty<'db>,
        span: Span<'db>,
    ) -> Option<MonoExpr<'db>> {
        let offset_ty = prefix.iter().rev().fold(Ty::unit(self.db), |tail, head| {
            Ty::named(
                self.db,
                TyCtor::Builtin(BuiltinTyCtor::Pair),
                vec![*head, tail],
            )
        });
        let proxy_ty = self.canonical_std_adt_ty("Proxy", vec![offset_ty])?;
        let proxy = MonoExpr {
            span,
            ty: self.mono_ty(proxy_ty, "contract field offset proxy", span)?,
            kind: MonoExprKind::Proxy(self.mono_ty(
                offset_ty,
                "contract field offset type",
                span,
            )?),
        };
        let offset = self.resolved_contract_field_class_call(
            site,
            "StorageSize",
            "size",
            vec![proxy],
            Ty::word(self.db),
            span,
        )?;
        let storage_ty = self.canonical_std_adt_ty("storage", vec![field_ty])?;
        let mono_storage_ty = self.mono_ty(storage_ty, "contract field storage reference", span)?;
        Some(MonoExpr {
            span,
            ty: mono_storage_ty,
            kind: MonoExprKind::TypeAnnot {
                expr: Box::new(offset),
                ty: mono_storage_ty,
            },
        })
    }

    /// What to record for the slots of the fields of `contract`.
    ///
    /// In a module that sees std's field-access classes, field `i` gets the
    /// expression that an access to it builds, so folding it yields the slot the
    /// generated code uses. Specializing it may add functions to the driver's
    /// tables; the caller discards them with the diagnostics.
    pub(super) fn field_slot_plan(&mut self, contract: DefId<'db>) -> FieldSlotPlan<'db> {
        let Some((module, declaration)) = self.contract_declaration(contract) else {
            return FieldSlotPlan::Expressions(Vec::new());
        };
        let fields = declaration.fields(self.db);
        match self.field_access_support(module) {
            FieldAccessSupport::None => return FieldSlotPlan::ByDeclaration,
            FieldAccessSupport::Partial => {
                return FieldSlotPlan::Expressions(vec![None; fields.len()]);
            }
            FieldAccessSupport::Full => {}
        }
        let site = FieldSite { module, depth: 0 };
        let span = declaration.span(self.db);
        let Some(field_tys) = self.contract_field_tys(contract, &TySubst::default(), span) else {
            return FieldSlotPlan::Expressions(vec![None; fields.len()]);
        };
        // A field is placed after the fields before it, so one type that is
        // not closed leaves it and every later field without an expression.
        let closed = field_tys
            .iter()
            .take_while(|ty| ty_is_closed(self.db, **ty))
            .count();
        let expressions = (0..fields.len())
            .map(|index| {
                if index >= closed {
                    return None;
                }
                let span = fields[index].name().span(self.db);
                self.storage_ref_after(site, &field_tys[..index], field_tys[index], span)
            })
            .collect();
        FieldSlotPlan::Expressions(expressions)
    }
}

impl<'db> Driver<'db> {
    /// Every function that specialization has produced so far, in the order the
    /// module lists them.
    pub(super) fn function_items(&self) -> Vec<MonoItem<'db>> {
        let mut items = Vec::new();
        for key in &self.spec_order {
            if let Some(fun) = self.mono_funs.get(key) {
                items.push(MonoItem::Function(fun.clone()));
            }
        }
        for key in &self.synthetic_order {
            if let Some(fun) = self.synthetic_funs.get(key) {
                items.push(MonoItem::Function(fun.clone()));
            }
        }
        for key in &self.derived_storage_order {
            if let Some(fun) = self.derived_storage_funs.get(key) {
                items.push(MonoItem::Function(fun.clone()));
            }
        }
        for key in &self.derived_abi_order {
            if let Some(fun) = self.derived_abi_funs.get(key) {
                items.push(MonoItem::Function(fun.clone()));
            }
        }
        for key in &self.derived_class_order {
            if let Some(fun) = self.derived_class_funs.get(key) {
                items.push(MonoItem::Function(fun.clone()));
            }
        }
        items
    }

    /// Records, for each contract of the evaluated `module`, where its declared
    /// fields are in storage. Only debug information reads the record.
    ///
    /// The slot of a field is the number its `storage_ref_after` expression
    /// folds to, the expression that every access to the field builds. It is
    /// folded here once for each declared field, so a field that no code
    /// accesses has a slot too, in an evaluator of its own on the functions as
    /// specialization produced them. That evaluator does not touch `module`, and
    /// the diagnostics and functions that building the expressions adds are
    /// dropped, so nothing the compiler emits depends on this.
    ///
    /// `folded` is what the evaluation of `module` folded at access sites; a
    /// recorded slot that differs from it is a bug.
    pub(super) fn record_field_slots(
        &mut self,
        mut module: MonoModule<'db>,
        folded: &[(MonoTy<'db>, u64)],
        options: EvaluateOptions,
    ) -> MonoModule<'db> {
        let diagnostics = self.diagnostics.len();
        let mut plans = Vec::new();
        for (index, item) in module.items.iter().enumerate() {
            if let MonoItem::Contract(contract) = item {
                plans.push((index, self.field_slot_plan(contract.def)));
            }
        }
        while let Some(pending) = self.queue.pop_front() {
            self.specialize_pending(pending);
        }
        let exprs = plans
            .iter()
            .flat_map(|(_, plan)| match plan {
                FieldSlotPlan::ByDeclaration => Vec::new(),
                FieldSlotPlan::Expressions(exprs) => exprs.clone(),
            })
            .collect::<Vec<_>>();
        let offset_tys = exprs
            .iter()
            .map(|expr| expr.as_ref().and_then(field_offset_ty))
            .collect::<Vec<_>>();
        let mut slots = if exprs.iter().any(Option::is_some) {
            let probe = MonoModule {
                module: module.module,
                frontend_desugar: module.frontend_desugar.clone(),
                entry_points: Vec::new(),
                items: module
                    .items
                    .iter()
                    .filter(|item| matches!(item, MonoItem::Contract(_)))
                    .cloned()
                    .chain(self.function_items())
                    .collect(),
            };
            crate::evaluate::fold_numbers(self.db, &probe, options, exprs)
        } else {
            vec![None; exprs.len()]
        };
        self.diagnostics.truncate(diagnostics);

        // The slot of a field is what the access sites to it fold. A size that
        // evaluation folded at an access site and the size of the same type
        // folded here are the same number, or the record is wrong.
        for (folded_ty, folded_size) in folded {
            for (offset_ty, slot) in offset_tys.iter().zip(&slots) {
                if let (Some(offset_ty), Some(slot)) = (offset_ty, slot)
                    && offset_ty == folded_ty
                {
                    debug_assert_eq!(
                        slot, folded_size,
                        "recorded slot differs from the slot folded at an access site"
                    );
                }
            }
        }

        let mut slots = slots.drain(..);
        for (index, plan) in plans {
            let MonoItem::Contract(contract) = &mut module.items[index] else {
                continue;
            };
            contract.field_slots = match plan {
                FieldSlotPlan::ByDeclaration => MonoFieldSlots::ByDeclaration,
                FieldSlotPlan::Expressions(exprs) => {
                    MonoFieldSlots::Evaluated(slots.by_ref().take(exprs.len()).collect())
                }
            };
        }
        module
    }
}

/// The type whose size the field expression `expr` computes.
fn field_offset_ty<'db>(expr: &MonoExpr<'db>) -> Option<MonoTy<'db>> {
    let MonoExprKind::TypeAnnot { expr, .. } = &expr.kind else {
        return None;
    };
    let MonoExprKind::Call { args, .. } = &expr.kind else {
        return None;
    };
    match args.as_slice() {
        [
            MonoExpr {
                kind: MonoExprKind::Proxy(offset_ty),
                ..
            },
        ] => Some(*offset_ty),
        _ => None,
    }
}
