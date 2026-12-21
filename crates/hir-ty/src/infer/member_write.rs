use super::*;

/// A named field and the instantiated product types needed to preserve its siblings.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct MemberProjection<'db, T = Ty<'db>> {
    pub adt: DefId<'db>,
    pub field: usize,
    pub receiver_ty: T,
    pub field_tys: Vec<T>,
}

/// The normal inferred expression for the assigned value. For a compound
/// write, the operator occurrence carries the same evidence as in a bare
/// local assignment. Only its generated operand reads the saved leaf.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum MemberWriteValue<'db> {
    Plain(Id<Expr<'db>>),
    Compound {
        operator: Id<Expr<'db>>,
        old_leaf: Id<Expr<'db>>,
    },
}

/// A write through named fields of one lexical value, in root-to-leaf order.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct MemberWrite<'db, T = Ty<'db>> {
    pub body: FuncBody<'db>,
    pub target: Id<Expr<'db>>,
    pub root: Id<Expr<'db>>,
    pub binder: hir_nameres::Resolution<'db>,
    pub projections: Vec<MemberProjection<'db, T>>,
    pub value: MemberWriteValue<'db>,
}

impl<'db> InferenceResult<'db> {
    /// The resolved lexical place for this assignment, when one was inferred.
    pub fn member_write(
        &self,
        body: FuncBody<'db>,
        target: Id<Expr<'db>>,
    ) -> Option<&MemberWrite<'db>> {
        self.member_writes
            .iter()
            .find(|w| w.body == body && w.target == target)
    }
}

/// A field-read check fills a slot only when its occurrence belongs to a write target.
pub(super) enum MemberSelection<'db> {
    Unresolved,
    Reference,
    Staged,
    Field(MemberProjection<'db, InferTy<'db>>),
}

pub(super) type MemberSelections<'db> =
    FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), MemberSelection<'db>>;

pub(super) struct MemberPath<'db> {
    root: Id<Expr<'db>>,
    fields: Vec<Id<Expr<'db>>>,
}

pub(super) enum MemberTarget<'db> {
    Binder {
        root: Id<Expr<'db>>,
        binder: hir_nameres::Resolution<'db>,
        projections: Vec<MemberProjection<'db, InferTy<'db>>>,
    },
    Temporary,
    Diagnosed,
    Outside,
}

impl<'db> InferCtx<'db> {
    pub(super) fn request_member_path(
        &mut self,
        body: FuncBody<'db>,
        mut root: Id<Expr<'db>>,
    ) -> MemberPath<'db> {
        let mut fields = Vec::new();
        while let ExprKind::Field { base, .. } = body.exprs(self.db)[root].kind {
            self.requested_members
                .insert((body, root), MemberSelection::Unresolved);
            fields.push(root);
            root = base;
        }
        fields.reverse();
        MemberPath { root, fields }
    }

    /// Consume every requested slot, including on an ill-typed path. A missing
    /// or hidden field was diagnosed by the read checker. Reference projections
    /// retain their existing assignment diagnostics; a staged projection rooted
    /// at a binding of `comptime` type is reported by the comptime checker.
    pub(super) fn resolve_member_target(
        &mut self,
        body: FuncBody<'db>,
        path: MemberPath<'db>,
    ) -> MemberTarget<'db> {
        let mut projections = Vec::with_capacity(path.fields.len());
        let mut excluded = false;
        let mut staged = false;
        for field in &path.fields {
            match self.requested_members.remove(&(body, *field)) {
                Some(MemberSelection::Field(projection)) => projections.push(projection),
                Some(MemberSelection::Reference) => excluded = true,
                Some(MemberSelection::Staged) => staged = true,
                _ => {}
            }
        }
        if staged && self.is_staged_binding(body, path.root) {
            return MemberTarget::Diagnosed;
        }
        if excluded || staged {
            return MemberTarget::Outside;
        }
        let root = path.root;
        if let Some(
            binder @ (hir_nameres::Resolution::Local(_) | hir_nameres::Resolution::Param(_)),
        ) = self.expr_resolutions.get(&(body, root))
        {
            if projections.len() == path.fields.len() {
                return MemberTarget::Binder {
                    root,
                    binder: binder.clone(),
                    projections,
                };
            }
            if path
                .fields
                .iter()
                .any(|&id| self.expr_is_poisoned(body, id))
            {
                return MemberTarget::Diagnosed;
            }
        }
        if projections.len() == path.fields.len()
            && matches!(
                body.exprs(self.db)[root].kind,
                ExprKind::Call { .. } | ExprKind::DotCtor { .. } | ExprKind::If { .. }
            )
        {
            return MemberTarget::Temporary;
        }
        MemberTarget::Outside
    }

    /// A `let` or a pattern name of `comptime` type (annotated, or by its
    /// initializer or scrutinee), or a parameter of `comptime` type: the
    /// bindings whose writes the comptime checker refuses (`SC0257`).
    fn is_staged_binding(&mut self, body: FuncBody<'db>, root: Id<Expr<'db>>) -> bool {
        let staged = |ctx: &mut Self, ty: Option<InferTy<'db>>| {
            ty.is_some_and(|ty| {
                let ty = ctx.engine.resolve(ty);
                matches!(ctx.normalize_aliases(ty), InferTy::Comptime(_))
            })
        };
        match self.expr_resolutions.get(&(body, root)).cloned() {
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt })) => {
                staged(self, self.let_tys.get(&(body, stmt)).cloned())
            }
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern {
                body,
                pat,
            })) => staged(self, self.pat_tys_for_locals.get(&(body, pat)).cloned()),
            Some(hir_nameres::Resolution::Param(param)) => {
                let index = param.index.as_u32();
                let declared = param.body == self.root_body
                    || self
                        .lambda_param(param.body, index as usize)
                        .is_some_and(|param| {
                            matches!(
                                param,
                                FuncParam::Typed { .. }
                                    | FuncParam::Untyped {
                                        comptime: Some(_),
                                        ..
                                    }
                            )
                        });
                declared && staged(self, self.param_tys.get(&(param.body, index)).cloned())
            }
            _ => false,
        }
    }

    /// The declared parameter of a lambda nested in the root body. The
    /// lambda is still being inferred here, so it is found in the syntax.
    fn lambda_param(&self, lambda: FuncBody<'db>, index: usize) -> Option<FuncParam<'db>> {
        let mut bodies = vec![self.root_body];
        while let Some(body) = bodies.pop() {
            for (_, expr) in body.exprs(self.db).iter() {
                if let ExprKind::Lambda { params, body, .. } = &expr.kind {
                    if *body == lambda {
                        return params.atom().get(index).cloned();
                    }
                    bodies.push(*body);
                }
            }
        }
        None
    }

    pub(super) fn record_member_write(
        &mut self,
        body: FuncBody<'db>,
        target: Id<Expr<'db>>,
        place: MemberTarget<'db>,
        rhs: Id<Expr<'db>>,
        old_leaf: Option<Id<Expr<'db>>>,
    ) {
        let (expected, actual) = match place {
            MemberTarget::Binder {
                root,
                binder,
                projections,
            } => {
                let value = match old_leaf {
                    Some(old_leaf) => MemberWriteValue::Compound {
                        operator: rhs,
                        old_leaf,
                    },
                    None => MemberWriteValue::Plain(rhs),
                };
                self.member_writes.push(MemberWrite {
                    body,
                    target,
                    root,
                    binder,
                    projections,
                    value,
                });
                return;
            }
            MemberTarget::Diagnosed => return,
            MemberTarget::Temporary => (
                "a struct field rooted at a local or parameter",
                "a temporary struct value",
            ),
            MemberTarget::Outside => (
                "struct field of a contract storage variable",
                "non-storage struct field assignment",
            ),
        };
        self.emit_expr_error(
            body,
            target,
            TypeckDiagnostic::Mismatch {
                span: self.expr_label_span(body, target),
                expected: expected.to_owned(),
                actual: actual.to_owned(),
            },
        );
    }
}
