//! The places of contract fields in storage.
//!
//! A contract field is not given a slot by a table. In a module that sees std's
//! field-access classes, the slot of a field is `StorageSize.size` of the
//! right-nested product of the types of the fields declared before it, and the
//! evaluator folds that call wherever the field is accessed. This file is the one
//! home of that construction: the access sites in function bodies build it
//! through [`Driver::storage_ref_after`]. The record of the slot of each declared
//! field (for debug output, on request) does not build a product for each field:
//! std's `StorageSize` of a product is the sum of the sizes of its two types, so
//! the slot is the sum of the sizes of the types before the field, and the record
//! folds the size of each type once ([`Driver::size_of`]). The library can be
//! replaced, so the record checks, for the types of each contract, that the size
//! of `()` is 0 and that the instance for a product adds, and it drops the slots
//! of a contract that an access site folds differently, in every build.

use super::*;
use crate::evaluate::{ContractSizes, FieldSizes};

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
    /// The fields have no slot: the module sees only some of std's classes, or
    /// the types of the fields are not available. The number is that of the
    /// declared fields.
    Unavailable(usize),
    /// The calls that the slots are worked out and checked from, and what is
    /// needed to name, afterwards, the product of the types before a field.
    Fields {
        sizes: ContractSizes<'db>,
        field_tys: Vec<Ty<'db>>,
        span: Span<'db>,
    },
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

    /// The right-nested product `(t0, (t1, ... (tn, ())))` of `tys`, the type
    /// whose `StorageSize` is the slot after the storage of `tys`.
    pub(super) fn product_ty(&self, tys: &[Ty<'db>]) -> Ty<'db> {
        tys.iter().rev().fold(Ty::unit(self.db), |tail, head| {
            Ty::named(
                self.db,
                TyCtor::Builtin(BuiltinTyCtor::Pair),
                vec![*head, tail],
            )
        })
    }

    /// The slot after the storage of the `prefix` types: the size of their
    /// product (see [`Self::size_of`]).
    pub(super) fn offset_after(
        &mut self,
        site: FieldSite<'db>,
        prefix: &[Ty<'db>],
        span: Span<'db>,
    ) -> Option<MonoExpr<'db>> {
        self.size_of(site, self.product_ty(prefix), span)
    }

    /// The call of `StorageSize.size` on the proxy of `offset_ty`.
    pub(super) fn size_of(
        &mut self,
        site: FieldSite<'db>,
        offset_ty: Ty<'db>,
        span: Span<'db>,
    ) -> Option<MonoExpr<'db>> {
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
        self.resolved_contract_field_class_call(
            site,
            "StorageSize",
            "size",
            vec![proxy],
            Ty::word(self.db),
            span,
        )
    }

    /// A `storage<field_ty>` reference to the slot after the storage of the
    /// `prefix` types (see [`Self::offset_after`]).
    pub(super) fn storage_ref_after(
        &mut self,
        site: FieldSite<'db>,
        prefix: &[Ty<'db>],
        field_ty: Ty<'db>,
        span: Span<'db>,
    ) -> Option<MonoExpr<'db>> {
        let offset = self.offset_after(site, prefix, span)?;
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
    /// In a module that sees std's field-access classes, the slot of a field is
    /// the size of the product of the types before it, which is the sum of their
    /// sizes if std's `StorageSize` of `()` is 0 and its instance for a product
    /// adds the sizes of its two types. The library can be replaced, so the plan
    /// also has the calls that let the record see that this holds for the types
    /// of the contract (see `fold_field_slots`). Building the calls may add
    /// functions to the driver's tables; recording is the last thing the driver
    /// does and drops them.
    pub(super) fn field_slot_plan(&mut self, contract: DefId<'db>) -> FieldSlotPlan<'db> {
        let Some((module, declaration)) = self.contract_declaration(contract) else {
            return FieldSlotPlan::Unavailable(0);
        };
        let fields = declaration.fields(self.db);
        match self.field_access_support(module) {
            FieldAccessSupport::None => return FieldSlotPlan::ByDeclaration,
            FieldAccessSupport::Partial => return FieldSlotPlan::Unavailable(fields.len()),
            FieldAccessSupport::Full => {}
        }
        let site = FieldSite { module, depth: 0 };
        let span = declaration.span(self.db);
        let Some(field_tys) = self.contract_field_tys(contract, &TySubst::default(), span) else {
            return FieldSlotPlan::Unavailable(fields.len());
        };
        let sizes = ContractSizes {
            // The slot of the first field is the size of `()`. A contract with no
            // field has no slot to work out.
            unit: (!fields.is_empty())
                .then(|| self.offset_after(site, &[], span))
                .flatten(),
            fields: Vec::new(),
        };
        // The slot of a field is the size of the types before it, so a type that
        // is not closed leaves every field after it without a slot, and the field
        // of that type keeps its own.
        let closed = field_tys
            .iter()
            .take_while(|ty| ty_is_closed(self.db, **ty))
            .count();
        // A size is needed for a closed type that a later field follows.
        let sized = |at: usize| at < closed && at + 1 < fields.len();
        let steps = (0..fields.len())
            .map(|index| {
                if !sized(index) {
                    return FieldSizes::default();
                }
                let span = fields[index].name().span(self.db);
                let size = self.size_of(site, field_tys[index], span);
                let alone = self.offset_after(site, &field_tys[index..=index], span);
                let next = sized(index + 1)
                    .then(|| self.offset_after(site, &field_tys[index..=index + 1], span))
                    .flatten();
                FieldSizes { size, alone, next }
            })
            .collect();
        FieldSlotPlan::Fields {
            sizes: ContractSizes {
                fields: steps,
                ..sizes
            },
            field_tys,
            span,
        }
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
    /// The slot of a field is the sum of the sizes of the types before it, which
    /// is what `StorageSize` of the product of those types folds to in the code
    /// that accesses the field if the library's size of `()` is 0 and its
    /// instance for a product adds. Both are checked here, for the types of each
    /// contract, before a slot is recorded (`fold_field_slots`), and so is every
    /// slot against what the access sites fold, whatever the build. The size of
    /// each type is folded once, in an evaluator of its own with a budget of its
    /// own for each size, over the functions as specialization produced them, so
    /// that a field that no code accesses has a slot too, and the work is linear
    /// in the number of distinct types. The driver is consumed: the functions that
    /// building the calls specializes and the diagnostics they raise end with it,
    /// and nothing the compiler emits depends on this.
    ///
    /// `folded` is what the evaluation of `module` folded at access sites, by the
    /// type whose size it is. A contract with a field whose access folded a slot
    /// other than the recorded one has no slot at all: its sizes do not add up as
    /// the record assumed.
    pub(super) fn record_field_slots(
        mut self,
        mut module: MonoModule<'db>,
        folded: &[(MonoTy<'db>, u64)],
        options: EvaluateOptions,
    ) -> MonoModule<'db> {
        let mut plans = Vec::new();
        for (index, item) in module.items.iter().enumerate() {
            if let MonoItem::Contract(contract) = item {
                plans.push((index, self.field_slot_plan(contract.def)));
            }
        }
        while let Some(pending) = self.queue.pop_front() {
            self.specialize_pending(pending);
        }
        // A contract with no declared field has no slot to work out, and the
        // functions are copied for the others only.
        let sizes = plans
            .iter()
            .filter_map(|(_, plan)| match plan {
                FieldSlotPlan::Fields { sizes, .. } if !sizes.fields.is_empty() => Some(sizes),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut slots = if sizes.is_empty() {
            Vec::new()
        } else {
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
            crate::evaluate::fold_field_slots(self.db, probe, options, &sizes)
        }
        .into_iter();

        for (index, plan) in plans {
            let contract_slots = match plan {
                FieldSlotPlan::ByDeclaration => None,
                FieldSlotPlan::Unavailable(count) => Some(vec![None; count]),
                FieldSlotPlan::Fields { sizes, .. } if sizes.fields.is_empty() => Some(Vec::new()),
                FieldSlotPlan::Fields {
                    field_tys, span, ..
                } => {
                    let mut contract_slots = slots.next().unwrap_or_default();
                    if self.slots_disagree_with_access_sites(
                        &contract_slots,
                        &field_tys,
                        span,
                        folded,
                    ) {
                        contract_slots.fill(None);
                    }
                    Some(contract_slots)
                }
            };
            let MonoItem::Contract(contract) = &mut module.items[index] else {
                continue;
            };
            contract.field_slots = match contract_slots {
                Some(slots) => MonoFieldSlots::Evaluated(slots),
                None => MonoFieldSlots::ByDeclaration,
            };
        }
        module
    }

    /// Whether the evaluation of an access to a field of the contract folded a
    /// slot other than the recorded one for it: the access takes the size of the
    /// product of the types before the field, and the record has the slot of
    /// that field. The products are built only when an access was folded.
    fn slots_disagree_with_access_sites(
        &mut self,
        slots: &[Option<u64>],
        field_tys: &[Ty<'db>],
        span: Span<'db>,
        folded: &[(MonoTy<'db>, u64)],
    ) -> bool {
        if folded.is_empty() {
            return false;
        }
        slots.iter().enumerate().any(|(index, slot)| {
            let Some(slot) = slot else { return false };
            let product = self.product_ty(&field_tys[..index]);
            let Some(before) = self.mono_ty(product, "contract field offset type", span) else {
                return false;
            };
            folded
                .iter()
                .any(|(ty, size)| ty.ty() == before.ty() && size != slot)
        })
    }
}
