use super::*;

impl<'db> InferCtx<'db> {
    pub(super) fn infer_struct_field_assign(
        &mut self,
        body: FuncBody<'db>,
        op: AssignOp,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
        compound_read: Option<Id<Expr<'db>>>,
    ) -> bool {
        let ExprKind::Field { base, .. } = body.exprs(self.db).get(lhs).kind else {
            return false;
        };
        // Namespace-qualified contract fields still use the ordinary field path.
        if self.expr_resolutions.contains_key(&(body, lhs)) {
            return false;
        }
        let path = (!self.is_contract_field_assign_target_expr(body, base))
            .then(|| self.request_member_path(body, lhs));
        let field_ty = self.infer_expr(body, lhs);
        let place = path.map(|path| self.resolve_member_target(body, path));
        if self.reject_mapping_value_write(body, lhs, rhs, field_ty.clone()) {
            return true;
        }
        if let Some(op) = op.binary_op() {
            self.infer_bin_op(body, lhs, lhs, op, rhs, Some(field_ty));
        } else {
            self.infer_expr_expected(body, rhs, Some(field_ty));
        }
        if let Some(place) = place {
            self.record_member_write(body, lhs, place, rhs, compound_read);
            return true;
        }
        if let Some(hir_nameres::Resolution::Field(field)) =
            self.expr_resolutions.get(&(body, base)).cloned()
            && let Some(storage_ty) = self.infer_storage_ref_expr(body, base, false)
        {
            let value_ty = self.instantiate_field(field, ObligationSource::Scheme);
            let class = if self.lookup_class_id("Assign").is_some() {
                "Assign"
            } else {
                "CanWrite"
            };
            self.push_storage_write(class, storage_ty, value_ty, body, lhs, rhs);
        }
        true
    }

    /// A bare mapping tag can be the member of a handwritten aggregate, or
    /// the inferred place when the source imports mapping without storage.
    /// Neither permits replacing the mapping. A local storage handle can rebind.
    fn reject_mapping_value_write(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
        ty: InferTy<'db>,
    ) -> bool {
        let ty = self.normalize_aliases(ty);
        if !matches!(self.engine.resolve(ty), InferTy::Named { ctor: TyCtor::User(user), .. }
            if crate::support::is_canonical_std_def_named(self.db, user.def, "mapping"))
        {
            return false;
        }
        self.infer_expr(body, rhs);
        self.emit_expr_error(
            body,
            lhs,
            TypeckDiagnostic::WholeMappingWrite {
                span: self.expr_label_span(body, lhs),
            },
        );
        true
    }

    pub(super) fn infer_storage_index_read(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
    ) -> Option<InferTy<'db>> {
        let base_ty = self.infer_storage_ref_expr(body, base, true)?;
        let value_ref_ty = self.infer_storage_index_ref_ty(body, index, base_ty)?;
        Some(self.storage_load_ty(body, expr, value_ref_ty))
    }

    pub(super) fn infer_storage_assign(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> bool {
        if !self.is_storage_assign_target_expr(body, lhs) {
            return false;
        }
        let Some(lhs_ty) = self.infer_storage_ref_expr(body, lhs, false) else {
            return false;
        };
        if self.reject_mapping_value_write(body, lhs, rhs, lhs_ty.clone()) {
            return true;
        }
        let is_contract_field = self.is_contract_field_assign_target_expr(body, lhs);
        let uses_assign = is_contract_field && self.lookup_class_id("Assign").is_some();
        if matches!(body.exprs(self.db).get(rhs).kind, ExprKind::Array(_)) && is_contract_field {
            return self.infer_storage_array_literal_assign(body, lhs, rhs, lhs_ty);
        }
        // A leading-dot constructor is resolved when its expression is typed,
        // before the `Assign` or `CanWrite` instance chooses a value type, so
        // it names a constructor of the declared type of the location.
        let shorthand_ty = if self.is_shorthand_ctor_expr(body, rhs) {
            self.storage_value_ty(lhs_ty.clone())
        } else {
            None
        };
        let expected_rhs = if let Some(shorthand_ty) = shorthand_ty {
            shorthand_ty
        } else if uses_assign {
            self.engine.fresh_var()
        } else {
            self.loaded_ty_for_storage_ty(lhs_ty.clone())
                .unwrap_or_else(|| self.engine.fresh_var())
        };
        let rhs_ty = self.infer_expr_expected(body, rhs, Some(expected_rhs.clone()));
        self.unify_expr(body, rhs, expected_rhs, rhs_ty.clone());
        // A specific Assign may accept a different type than the reader returns.
        let class = if uses_assign { "Assign" } else { "CanWrite" };
        self.push_storage_write(class, lhs_ty, rhs_ty.clone(), body, lhs, rhs);
        self.expr_tys.push((body, lhs, rhs_ty));
        true
    }

    /// Whether the value of `expr` is a leading-dot constructor such as `.B`,
    /// directly or in a branch of a conditional expression.
    fn is_shorthand_ctor_expr(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> bool {
        match body.exprs(self.db).get(expr).kind {
            ExprKind::DotCtor { .. } => true,
            ExprKind::If {
                then_expr,
                else_expr,
                ..
            } => {
                self.is_shorthand_ctor_expr(body, then_expr)
                    || self.is_shorthand_ctor_expr(body, else_expr)
            }
            _ => false,
        }
    }

    /// The declared type `t` of a storage location of type `storage<t>`.
    fn storage_value_ty(&mut self, ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let storage_ctor = self.storage_type_ctor()?;
        let ty = self.normalize_aliases(ty);
        let InferTy::Named { ctor, mut args } = self.engine.resolve(ty) else {
            return None;
        };
        (ctor == storage_ctor && args.len() == 1).then(|| args.remove(0))
    }

    fn is_contract_field_assign_target_expr(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> bool {
        if matches!(
            self.expr_resolutions.get(&(body, expr)),
            Some(hir_nameres::Resolution::Field(_))
        ) {
            return true;
        }
        match body.exprs(self.db).get(expr).kind {
            ExprKind::TypeAnnot { expr, .. } => {
                self.is_contract_field_assign_target_expr(body, expr)
            }
            _ => false,
        }
    }

    fn is_storage_assign_target_expr(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> bool {
        if matches!(
            self.expr_resolutions.get(&(body, expr)),
            Some(hir_nameres::Resolution::Field(_))
        ) {
            return true;
        }
        match body.exprs(self.db).get(expr).kind {
            ExprKind::Index { .. } => true,
            ExprKind::TypeAnnot { expr, .. } => self.is_storage_assign_target_expr(body, expr),
            _ => false,
        }
    }

    /// `m[i] = v` on a memory array writes the element in place, so `v` must
    /// have the element type.
    pub(super) fn infer_memory_array_index_assign(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> bool {
        let Some((_, base, index)) = self.read_only_array_index_parts(body, lhs) else {
            return false;
        };
        let base_ty = self.infer_expr(body, base);
        let Some(elem_ty) = self.memory_dyn_array_elem_ty(base_ty) else {
            return false;
        };
        let index_ty = self.infer_expr(body, index);
        self.push_typedef_word_obligation(index_ty, ObligationSource::Scheme);
        self.push_typedef_word_obligation(elem_ty.clone(), ObligationSource::Scheme);
        let lhs_ty = self.record_read_only_array_index_lhs_ty(body, lhs, elem_ty);
        let rhs_ty = self.infer_expr_expected(body, rhs, Some(lhs_ty.clone()));
        self.unify_expr(body, rhs, lhs_ty, rhs_ty);
        true
    }

    /// `c[i] = v` on a user-defined collection stores through the std
    /// `LValueIdxAccess` instance for `(c, i)`, as `assignRef(lidx(c, i), v)`
    /// does: the reference that the instance yields takes `v` through
    /// `Assign`.
    pub(super) fn infer_user_collection_index_assign(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> bool {
        let Some((index_expr, base, index)) = self.read_only_array_index_parts(body, lhs) else {
            return false;
        };
        let base_ty = self.infer_expr(body, base);
        if self.is_non_std_mapping(base_ty.clone()) {
            // Diagnose the index as for a read. The failed write cannot
            // determine the type of a literal in a compound assignment.
            self.infer_expr(body, lhs);
            let rhs_ty = self.infer_expr(body, rhs);
            self.poison_failed_write(body, lhs, rhs, rhs_ty);
            return true;
        }
        if !matches!(
            self.engine.resolve(base_ty.clone()),
            InferTy::Named {
                ctor: TyCtor::User(_),
                ..
            }
        ) {
            return false;
        }
        let (Some(lvalue), Some(assign)) = (
            self.canonical_std_class("LValueIdxAccess"),
            self.canonical_std_class("Assign"),
        ) else {
            return false;
        };
        let index_ty = self.infer_expr(body, index);
        let ref_ty = self.engine.fresh_var();
        // Specialization reads the reference type from this obligation.
        self.pending.push(PendingObligation {
            class: lvalue,
            main: product_infer_ty(vec![base_ty, index_ty]),
            args: vec![ref_ty.clone()],
            source: ObligationSource::ClassMethod {
                body,
                expr: index_expr,
            },
        });
        let value_ty = self.engine.fresh_var();
        self.pending.push(PendingObligation {
            class: assign,
            main: ref_ty,
            args: vec![value_ty.clone()],
            source: ObligationSource::ClassMethod {
                body,
                expr: index_expr,
            },
        });
        let lhs_ty = self.record_read_only_array_index_lhs_ty(body, lhs, value_ty);
        let rhs_ty = self.infer_expr_expected(body, rhs, Some(lhs_ty.clone()));
        self.unify_expr(body, rhs, lhs_ty, rhs_ty);
        true
    }

    /// The std class called `name`, when the name in scope is that class.
    fn canonical_std_class(&self, name: &str) -> Option<ClassId<'db>> {
        self.lookup_class_id(name).filter(|class| {
            matches!(
                class,
                ClassId::User(def)
                    if crate::support::is_canonical_std_def_named(self.db, *def, name)
            )
        })
    }

    pub(super) fn reject_calldata_array_index_assign(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> bool {
        let Some((index_expr, base, index)) = self.read_only_array_index_parts(body, lhs) else {
            return false;
        };
        let base_ty = self.infer_expr(body, base);
        let (index_result_ty, expected) = if self.calldata_array_elem_ty(base_ty.clone()).is_some()
        {
            (
                self.infer_calldata_array_index_read(
                    body,
                    index_expr,
                    index,
                    base_ty.clone(),
                    None,
                ),
                "assignable storage-backed index",
            )
        } else if self.is_array_slice_ty(base_ty.clone()) {
            (
                self.infer_user_collection_index_read(
                    body,
                    index_expr,
                    index,
                    base_ty.clone(),
                    None,
                ),
                "assignable index (array slices are read-only)",
            )
        } else {
            return false;
        };

        let index_result_ty = index_result_ty.unwrap_or_else(|| self.engine.fresh_var());
        let lhs_ty = self.record_read_only_array_index_lhs_ty(body, lhs, index_result_ty);
        self.infer_expr_expected(body, rhs, Some(lhs_ty));
        let actual = self.display_infer_ty(base_ty);
        self.emit_expr_error(
            body,
            lhs,
            TypeckDiagnostic::Mismatch {
                span: self.expr_label_span(body, lhs),
                expected: expected.to_owned(),
                actual,
            },
        );
        true
    }

    fn is_array_slice_ty(&mut self, ty: InferTy<'db>) -> bool {
        matches!(
            self.engine.resolve(ty),
            InferTy::Named { ctor: TyCtor::User(user), .. }
                if crate::support::is_canonical_std_def_named(self.db, user.def, "arraySlice")
        )
    }

    /// `a[start:end]` is the std view `arraySlice<B>` over a base `B` with a
    /// `Length` instance; omitted bounds are filled by the std helpers.
    pub(super) fn infer_slice_expr(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        bounds: impl IntoIterator<Item = Id<Expr<'db>>>,
    ) -> InferTy<'db> {
        let base_ty = self.infer_expr(body, base);
        let uint256 =
            crate::support::canonical_std_adt_def(self.db, "uint256").map(|def| InferTy::Named {
                ctor: TyCtor::User(crate::UserTyCtor {
                    def,
                    kind: UserTyCtorKind::Adt,
                }),
                args: Vec::new(),
            });
        for bound in bounds {
            let actual = self.infer_expr_expected(body, bound, uint256.clone());
            if let Some(uint256) = uint256.clone() {
                self.unify_expr(body, bound, uint256, actual);
            }
        }
        let (Some(slice), Some(class)) = (
            crate::support::canonical_std_adt_def(self.db, "arraySlice"),
            self.lookup_class_id("Length"),
        ) else {
            return InferTy::Error;
        };
        self.pending.push(PendingObligation {
            class,
            main: base_ty.clone(),
            args: Vec::new(),
            source: ObligationSource::ClassMethod { body, expr },
        });
        InferTy::Named {
            ctor: TyCtor::User(crate::UserTyCtor {
                def: slice,
                kind: UserTyCtorKind::Adt,
            }),
            args: vec![base_ty],
        }
    }

    /// Returns the underlying index and its operands after peeling transparent
    /// type annotations from an assignment target.
    fn read_only_array_index_parts(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> Option<(Id<Expr<'db>>, Id<Expr<'db>>, Id<Expr<'db>>)> {
        match &body.exprs(self.db).get(expr).kind {
            ExprKind::Index { base, index } => Some((expr, *base, *index)),
            ExprKind::TypeAnnot { expr, .. } => self.read_only_array_index_parts(body, *expr),
            _ => None,
        }
    }

    /// Records the inferred index type through every transparent annotation on
    /// an immutable array assignment target, mirroring ordinary expression
    /// inference closely enough to retain annotation diagnostics and ExprTy
    /// entries even though the statement is rejected before generic typing.
    fn record_read_only_array_index_lhs_ty(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        index_ty: InferTy<'db>,
    ) -> InferTy<'db> {
        let kind = body.exprs(self.db).get(expr).kind.clone();
        match kind {
            ExprKind::Index { .. } => {
                self.expr_tys.push((body, expr, index_ty.clone()));
                index_ty
            }
            ExprKind::TypeAnnot { expr: inner, ty } => {
                let inner_ty = self.record_read_only_array_index_lhs_ty(body, inner, index_ty);
                let annotated_ty = self.lower_type_ref(ty);
                self.unify_expr(body, inner, annotated_ty.clone(), inner_ty);
                self.expr_tys.push((body, expr, annotated_ty.clone()));
                annotated_ty
            }
            _ => unreachable!("read-only array target was checked before recording its type"),
        }
    }

    fn infer_storage_ref_expr(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        record_current: bool,
    ) -> Option<InferTy<'db>> {
        let kind = body.exprs(self.db).get(expr).kind.clone();
        let ty = match kind {
            ExprKind::Index { base, index } => {
                let base_ty = self.infer_storage_ref_expr(body, base, true)?;
                self.infer_storage_index_ref_ty(body, index, base_ty)
            }
            ExprKind::TypeAnnot { expr: inner, ty } => {
                let inner_ty = self.infer_storage_ref_expr(body, inner, true)?;
                let annotated_ty = self.lower_type_ref(ty);
                self.unify_expr(body, expr, annotated_ty.clone(), inner_ty);
                self.expr_tys.push((body, expr, annotated_ty.clone()));
                return Some(annotated_ty);
            }
            _ => match self.expr_resolutions.get(&(body, expr)).cloned() {
                Some(hir_nameres::Resolution::Field(field)) => {
                    Some(self.instantiate_field_ref(field, ObligationSource::Scheme))
                }
                Some(hir_nameres::Resolution::Local(_) | hir_nameres::Resolution::Param(_)) => {
                    let inferred = self.infer_expr(body, expr);
                    if self.is_storage_collection_ref_ty(inferred.clone()) {
                        return Some(inferred);
                    }
                    return None;
                }
                _ => None,
            },
        }?;
        if record_current {
            self.expr_tys.push((body, expr, ty.clone()));
        }
        Some(ty)
    }

    fn infer_storage_index_ref_ty(
        &mut self,
        body: FuncBody<'db>,
        index: Id<Expr<'db>>,
        base_ty: InferTy<'db>,
    ) -> Option<InferTy<'db>> {
        if let Some((index_ty, value_ty)) = self.storage_mapping_args(base_ty.clone()) {
            let actual_index_ty = self.infer_expr_expected(body, index, Some(index_ty.clone()));
            self.unify_expr(body, index, index_ty, actual_index_ty);
            return Some(value_ty);
        }

        let (storage_ctor, elem_ty) = self.storage_array_elem_ty(base_ty)?;
        let index_ty = self.infer_expr(body, index);
        self.push_typedef_word_obligation(index_ty, ObligationSource::Scheme);
        Some(InferTy::Named {
            ctor: storage_ctor,
            args: vec![elem_ty],
        })
    }

    pub(super) fn infer_memory_array_index_read(
        &mut self,
        body: FuncBody<'db>,
        index: Id<Expr<'db>>,
        base_ty: InferTy<'db>,
    ) -> Option<InferTy<'db>> {
        let elem_ty = self.memory_dyn_array_elem_ty(base_ty)?;
        let index_ty = self.infer_expr(body, index);
        self.push_typedef_word_obligation(index_ty, ObligationSource::Scheme);
        self.push_typedef_word_obligation(elem_ty.clone(), ObligationSource::Scheme);
        Some(elem_ty)
    }

    pub(super) fn infer_calldata_array_index_read(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
        base_ty: InferTy<'db>,
        expected: Option<InferTy<'db>>,
    ) -> Option<InferTy<'db>> {
        self.calldata_array_elem_ty(base_ty.clone())?;
        self.infer_class_index_read(body, expr, index, base_ty, expected)
    }

    /// `a.length` without parentheses, as in Solidity: on a value that has no
    /// `length` field it is `Length.length(a)`, a `uint256`.
    pub(super) fn infer_length_property(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        receiver: InferTy<'db>,
    ) -> Option<InferTy<'db>> {
        let ExprKind::Field { field, .. } = &body.exprs(self.db).get(expr).kind else {
            return None;
        };
        if (*field.atom()).text(self.db) != "length" {
            return None;
        }
        let class = self.lookup_class_id("Length")?;
        if !matches!(
            class,
            ClassId::User(def)
                if crate::support::is_canonical_std_def_named(self.db, def, "Length")
        ) {
            return None;
        }
        let uint256 = crate::support::canonical_std_adt_def(self.db, "uint256")?;
        self.pending.push(PendingObligation {
            class,
            main: receiver,
            args: Vec::new(),
            source: ObligationSource::ClassMethod { body, expr },
        });
        Some(InferTy::Named {
            ctor: TyCtor::User(crate::UserTyCtor {
                def: uint256,
                kind: UserTyCtorKind::Adt,
            }),
            args: Vec::new(),
        })
    }

    /// `c[i]` on any other user-defined collection, such as an array slice,
    /// reads through the std `RValueIdxAccess` instance for `(c, i)`, as the
    /// reference `ridx` desugaring does.
    pub(super) fn infer_user_collection_index_read(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
        base_ty: InferTy<'db>,
        expected: Option<InferTy<'db>>,
    ) -> Option<InferTy<'db>> {
        if !matches!(
            self.engine.resolve(base_ty.clone()),
            InferTy::Named {
                ctor: TyCtor::User(_),
                ..
            }
        ) || self.is_non_std_mapping(base_ty.clone())
        {
            return None;
        }
        self.infer_class_index_read(body, expr, index, base_ty, expected)
    }

    fn infer_class_index_read(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
        base_ty: InferTy<'db>,
        expected: Option<InferTy<'db>>,
    ) -> Option<InferTy<'db>> {
        let class = self.lookup_class_id("RValueIdxAccess")?;
        if !matches!(
            class,
            ClassId::User(def)
                if crate::support::is_canonical_std_def_named(
                    self.db,
                    def,
                    "RValueIdxAccess",
                )
        ) {
            return None;
        }

        let index_ty = self.infer_expr(body, index);
        let result_ty = expected.unwrap_or_else(|| self.engine.fresh_var());
        self.pending.push(PendingObligation {
            class,
            main: product_infer_ty(vec![base_ty, index_ty]),
            args: vec![result_ty.clone()],
            source: ObligationSource::ClassMethod { body, expr },
        });
        Some(result_ty)
    }

    fn infer_storage_array_literal_assign(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
        lhs_ty: InferTy<'db>,
    ) -> bool {
        let rhs_ty = self.infer_expr(body, rhs);
        if let Some((storage_ctor, storage_elem_ty)) = self.storage_array_elem_ty(lhs_ty.clone())
            && let Some(value_elem_ty) = self.memory_dyn_array_elem_ty(rhs_ty)
        {
            let storage_elem_ref = InferTy::Named {
                ctor: storage_ctor,
                args: vec![storage_elem_ty],
            };
            self.push_storage_write(
                "CanWrite",
                storage_elem_ref,
                value_elem_ty.clone(),
                body,
                lhs,
                rhs,
            );
            self.push_typedef_word_obligation(value_elem_ty, ObligationSource::Scheme);
        } else {
            let expected_elem = self.engine.fresh_var();
            if let Some(expected_lhs) = self.storage_array_ty(expected_elem) {
                self.unify_expr(body, lhs, expected_lhs, lhs_ty.clone());
            }
        }
        self.expr_tys.push((body, lhs, lhs_ty));
        true
    }

    pub(super) fn is_storage_index_expr(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> bool {
        if matches!(
            self.expr_resolutions.get(&(body, expr)),
            Some(hir_nameres::Resolution::Field(_))
        ) {
            return true;
        }
        match &body.exprs(self.db).get(expr).kind {
            ExprKind::Index { base, .. } => {
                if self.is_storage_index_expr(body, *base) {
                    true
                } else {
                    let base_ty = self.infer_expr(body, *base);
                    self.is_storage_collection_ref_ty(base_ty)
                }
            }
            ExprKind::TypeAnnot { expr, .. } => self.is_storage_index_expr(body, *expr),
            _ => false,
        }
    }

    /// A mapping tag or a storage handle to one. Keep the definition so a
    /// non-std mapping cannot fall through to the user collection traits.
    fn mapping_index_base(&mut self, ty: InferTy<'db>) -> Option<(DefId<'db>, Vec<InferTy<'db>>)> {
        let ty = self.storage_value_ty(ty.clone()).unwrap_or(ty);
        let ty = self.normalize_aliases(ty);
        let InferTy::Named {
            ctor:
                TyCtor::User(crate::UserTyCtor {
                    def,
                    kind: UserTyCtorKind::Adt,
                }),
            args,
        } = self.engine.resolve(ty)
        else {
            return None;
        };
        (args.len() == 2 && def.name(self.db).as_deref() == Some("mapping")).then_some((def, args))
    }

    fn is_non_std_mapping(&mut self, ty: InferTy<'db>) -> bool {
        self.mapping_index_base(ty).is_some_and(|(def, _)| {
            !crate::support::is_canonical_std_def_named(self.db, def, "mapping")
        })
    }

    fn storage_mapping_args(&mut self, ty: InferTy<'db>) -> Option<(InferTy<'db>, InferTy<'db>)> {
        let (def, args) = self.mapping_index_base(ty)?;
        if !crate::support::is_canonical_std_def_named(self.db, def, "mapping") {
            return None;
        }
        let value = if let Some(storage_ctor) = self.storage_type_ctor() {
            InferTy::Named {
                ctor: storage_ctor,
                args: vec![args[1].clone()],
            }
        } else {
            args[1].clone()
        };
        Some((args[0].clone(), value))
    }

    fn is_storage_collection_ref_ty(&mut self, ty: InferTy<'db>) -> bool {
        self.storage_mapping_args(ty.clone()).is_some() || self.storage_array_elem_ty(ty).is_some()
    }

    fn storage_type_ctor(&self) -> Option<TyCtor<'db>> {
        self.lookup_type_resolution("storage")
            .and_then(type_ctor_from_resolution)
    }

    fn memory_type_ctor(&self) -> Option<TyCtor<'db>> {
        self.lookup_type_resolution("memory")
            .and_then(type_ctor_from_resolution)
    }

    pub(super) fn memory_dyn_array_ty(&mut self, elem_ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let memory = crate::support::canonical_std_adt_def(self.db, "memory")?;
        let dyn_array = crate::support::canonical_std_adt_def(self.db, "DynArray")?;
        Some(InferTy::Named {
            ctor: TyCtor::User(crate::UserTyCtor {
                def: memory,
                kind: UserTyCtorKind::Adt,
            }),
            args: vec![InferTy::Named {
                ctor: TyCtor::User(crate::UserTyCtor {
                    def: dyn_array,
                    kind: UserTyCtorKind::Adt,
                }),
                args: vec![elem_ty],
            }],
        })
    }

    fn storage_array_ty(&mut self, elem_ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let storage = crate::support::canonical_std_adt_def(self.db, "storage")?;
        let array = crate::support::canonical_std_adt_def(self.db, "array")?;
        Some(InferTy::Named {
            ctor: TyCtor::User(crate::UserTyCtor {
                def: storage,
                kind: UserTyCtorKind::Adt,
            }),
            args: vec![InferTy::Named {
                ctor: TyCtor::User(crate::UserTyCtor {
                    def: array,
                    kind: UserTyCtorKind::Adt,
                }),
                args: vec![elem_ty],
            }],
        })
    }

    pub(super) fn memory_dyn_array_elem_ty(&mut self, ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let memory = crate::support::canonical_std_adt_def(self.db, "memory")?;
        let dyn_array = crate::support::canonical_std_adt_def(self.db, "DynArray")?;
        let ty = self.normalize_aliases(ty);
        let InferTy::Named {
            ctor: TyCtor::User(memory_ctor),
            args: memory_args,
        } = self.engine.resolve(ty)
        else {
            return None;
        };
        if memory_ctor.def != memory || memory_args.len() != 1 {
            return None;
        }
        let inner = self.normalize_aliases(memory_args[0].clone());
        let InferTy::Named {
            ctor: TyCtor::User(array_ctor),
            args,
        } = self.engine.resolve(inner)
        else {
            return None;
        };
        (array_ctor.def == dyn_array && args.len() == 1).then(|| args[0].clone())
    }

    fn calldata_array_elem_ty(&mut self, ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let calldata = crate::support::canonical_std_adt_def(self.db, "calldata")?;
        let array = crate::support::canonical_std_adt_def(self.db, "array")?;
        let ty = self.normalize_aliases(ty);
        let InferTy::Named {
            ctor: TyCtor::User(calldata_ctor),
            args: calldata_args,
        } = self.engine.resolve(ty)
        else {
            return None;
        };
        if calldata_ctor.def != calldata || calldata_args.len() != 1 {
            return None;
        }
        let inner = self.normalize_aliases(calldata_args[0].clone());
        let InferTy::Named {
            ctor: TyCtor::User(array_ctor),
            args,
        } = self.engine.resolve(inner)
        else {
            return None;
        };
        (array_ctor.def == array && args.len() == 1).then(|| args[0].clone())
    }

    fn storage_array_elem_ty(&mut self, ty: InferTy<'db>) -> Option<(TyCtor<'db>, InferTy<'db>)> {
        let storage = crate::support::canonical_std_adt_def(self.db, "storage")?;
        let array = crate::support::canonical_std_adt_def(self.db, "array")?;
        let ty = self.normalize_aliases(ty);
        let InferTy::Named {
            ctor: storage_ctor @ TyCtor::User(storage_user),
            args: storage_args,
        } = self.engine.resolve(ty)
        else {
            return None;
        };
        if storage_user.def != storage || storage_args.len() != 1 {
            return None;
        }
        let inner = self.normalize_aliases(storage_args[0].clone());
        let InferTy::Named {
            ctor: TyCtor::User(array_user),
            args,
        } = self.engine.resolve(inner)
        else {
            return None;
        };
        (array_user.def == array && args.len() == 1).then(|| (storage_ctor, args[0].clone()))
    }

    fn lookup_class_id(&self, name: &str) -> Option<ClassId<'db>> {
        self.lookup_type_resolution(name)
            .and_then(class_id_from_resolution)
    }

    fn lookup_type_resolution(&self, name: &str) -> Option<hir_nameres::Resolution<'db>> {
        if let Some(module_id) =
            module_id_for_hir_module(self.db, self.module).or(self.entry_module)
        {
            let env = nameres::module_import_surface(self.db, module_id);
            let local = env
                .item_scope
                .as_ref()
                .and_then(|scope| scope.type_resolution(name));
            return local.or_else(|| env.types.get(name).cloned());
        }

        hir_nameres::item_scope_facts(self.db, self.module).type_resolution(name)
    }

    fn instantiate_field_ref(
        &mut self,
        field: hir_nameres::FieldId<'db>,
        source: ObligationSource<'db>,
    ) -> InferTy<'db> {
        let ty = self.instantiate_field(field, source);
        if let Some(storage_ctor) = self.storage_type_ctor() {
            InferTy::Named {
                ctor: storage_ctor,
                args: vec![ty],
            }
        } else {
            ty
        }
    }

    pub(super) fn instantiate_field_read(
        &mut self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
        field: hir_nameres::FieldId<'db>,
        source: ObligationSource<'db>,
    ) -> InferTy<'db> {
        let field_ref = self.instantiate_field_ref(field, source);
        self.storage_load_ty(body, expr, field_ref)
    }

    fn storage_load_ty(
        &mut self,
        _body: FuncBody<'db>,
        _expr: Id<Expr<'db>>,
        storage_ty: InferTy<'db>,
    ) -> InferTy<'db> {
        if self.storage_type_ctor().is_none() {
            return storage_ty;
        }
        let loaded = self
            .loaded_ty_for_storage_ty(storage_ty.clone())
            .unwrap_or_else(|| self.engine.fresh_var());
        // Reading an array field yields its storage handle. Requiring the
        // array's CanStore instance here would also require StorageCopy for
        // the element type, even though that constraint is only needed by a
        // whole-array write.
        if self.storage_array_elem_ty(loaded.clone()).is_some() {
            return loaded;
        }
        if let Some(class) = self.lookup_class_id("CanStore") {
            self.pending.push(PendingObligation {
                class,
                main: storage_ty,
                args: vec![loaded.clone()],
                source: ObligationSource::Scheme,
            });
        }
        loaded
    }

    fn loaded_ty_for_storage_ty(&mut self, ty: InferTy<'db>) -> Option<InferTy<'db>> {
        let Some(storage_ctor) = self.storage_type_ctor() else {
            return Some(ty);
        };
        let ty = self.normalize_aliases(ty);
        let InferTy::Named { ctor, args } = self.engine.resolve(ty.clone()) else {
            return None;
        };
        if ctor != storage_ctor || args.len() != 1 {
            return None;
        }
        let inner = self.normalize_aliases(args[0].clone());
        let inner = self.engine.resolve(inner);
        if self.is_mapping_adt_ty(inner.clone()) || self.is_storage_array_adt_ty(inner.clone()) {
            return Some(InferTy::Named {
                ctor: storage_ctor,
                args: vec![inner],
            });
        }
        if self.trait_env.is_some() {
            return None;
        }
        if self.is_memory_backed_storage_adt(inner.clone()) {
            let memory_ctor = self.memory_type_ctor()?;
            return Some(InferTy::Named {
                ctor: memory_ctor,
                args: vec![inner],
            });
        }
        Some(inner)
    }

    fn is_mapping_adt_ty(&mut self, ty: InferTy<'db>) -> bool {
        self.is_named_adt_ty(ty, "mapping", Some(2))
    }

    fn is_storage_array_adt_ty(&mut self, ty: InferTy<'db>) -> bool {
        let Some(array) = crate::support::canonical_std_adt_def(self.db, "array") else {
            return false;
        };
        let ty = self.normalize_aliases(ty);
        matches!(
            self.engine.resolve(ty),
            InferTy::Named {
                ctor: TyCtor::User(user),
                args,
            } if user.def == array && args.len() == 1
        )
    }

    fn is_memory_backed_storage_adt(&mut self, ty: InferTy<'db>) -> bool {
        self.is_named_adt_ty(ty.clone(), "string", Some(0))
            || self.is_named_adt_ty(ty, "bytes", Some(0))
    }

    fn is_named_adt_ty(&mut self, ty: InferTy<'db>, name: &str, arity: Option<usize>) -> bool {
        let ty = self.normalize_aliases(ty);
        let InferTy::Named {
            ctor:
                TyCtor::User(crate::UserTyCtor {
                    def,
                    kind: UserTyCtorKind::Adt,
                }),
            args,
        } = self.engine.resolve(ty)
        else {
            return false;
        };
        def.name(self.db).as_deref() == Some(name) && arity.is_none_or(|arity| args.len() == arity)
    }

    fn push_storage_write(
        &mut self,
        class_name: &str,
        storage_ty: InferTy<'db>,
        value_ty: InferTy<'db>,
        body: FuncBody<'db>,
        place: Id<Expr<'db>>,
        value: Id<Expr<'db>>,
    ) {
        let mut class = self.lookup_class_id(class_name);
        if !matches!(class, Some(ClassId::User(def)) if crate::support::is_canonical_std_def_named(self.db, def, class_name))
            && let InferTy::Named {
                ctor: TyCtor::User(user),
                ..
            } = self.engine.resolve(storage_ty.clone())
            && crate::support::is_canonical_std_def_named(self.db, user.def, "storage")
        {
            class = crate::support::sibling_class(self.db, user.def, class_name).map(ClassId::User);
        }
        if let Some(class) = class {
            self.pending.push(PendingObligation {
                class,
                main: storage_ty,
                args: vec![value_ty],
                source: ObligationSource::StorageWrite { body, place, value },
            });
        } else if self.storage_type_ctor().is_some() {
            // Without a storage library, raw contract fields use their declared
            // type directly. A library-defined storage reference needs a writer.
            let diagnostic = TypeckDiagnostic::MissingStorageWriter {
                span: self.expr_label_span(body, place),
                place: self.display_infer_ty(storage_ty),
                trait_available: false,
                storage_note: None,
            };
            self.poison_failed_write(body, place, value, value_ty);
            self.diagnostics.push(diagnostic);
        }
    }

    pub(super) fn push_typedef_word_obligation(
        &mut self,
        value_ty: InferTy<'db>,
        source: ObligationSource<'db>,
    ) {
        let Some(class) = self.lookup_class_id("Typedef") else {
            return;
        };
        let word = self.word();
        self.pending.push(PendingObligation {
            class,
            main: value_ty,
            args: vec![word],
            source,
        });
    }
}
