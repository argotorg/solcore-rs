use super::*;

pub(super) struct TypeckDiagnosticCollector<'db> {
    pub(super) db: &'db dyn Db,
    pub(super) module: ModuleId<'db>,
    pub(super) hir_module: Module<'db>,
    pub(super) env: nameres::ModuleEnv<'db>,
    pub(super) item_resolutions: hir_nameres::ItemResolutionMap<'db>,
    pub(super) trait_env: TraitEnvId<'db>,
    pub(super) diagnostics: Vec<AnyDiagnostic>,
    /// Evaluability facts of the functions read so far, shared by every body.
    pub(super) evaluability: EvaluabilityCache<'db>,
}

/// What decides whether the compile-time evaluator can reduce a call of a
/// function to a value, read from the function's own body: the
/// evaluator's own condition (`solcore-specialize`'s `evaluate::effects`,
/// mode `Inlining`), stated over HIR.
#[derive(Debug, Clone, Default)]
struct EvaluabilityFacts<'db> {
    /// The body has no loop, no access to contract storage, only the assembly
    /// the evaluator interprets (`crate::comptime_eval`), and no call of an
    /// intrinsic the evaluator does not fold outside an expression statement.
    local: bool,
    /// The functions called directly outside expression statements, whose
    /// evaluability the body's depends on.
    callees: Vec<DefId<'db>>,
}

#[derive(Default)]
pub(super) struct EvaluabilityTables<'db> {
    facts: FxHashMap<DefId<'db>, EvaluabilityFacts<'db>>,
    verdicts: FxHashMap<DefId<'db>, bool>,
}

pub(super) type EvaluabilityCache<'db> = std::rc::Rc<std::cell::RefCell<EvaluabilityTables<'db>>>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct LatentComptimeParam {
    index: usize,
    function: String,
    param: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SignatureRequirement {
    TopLevel,
    Method,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ComptimeValue {
    Comptime,
    Runtime,
    Deferred,
}

impl ComptimeValue {
    fn from_all(values: impl IntoIterator<Item = Self>) -> Self {
        let mut saw_deferred = false;
        for value in values {
            match value {
                ComptimeValue::Runtime => return ComptimeValue::Runtime,
                ComptimeValue::Deferred => saw_deferred = true,
                ComptimeValue::Comptime => {}
            }
        }
        if saw_deferred {
            ComptimeValue::Deferred
        } else {
            ComptimeValue::Comptime
        }
    }

    fn from_any_runtime(values: &[Self]) -> Self {
        if values.contains(&ComptimeValue::Runtime) {
            ComptimeValue::Runtime
        } else if values.contains(&ComptimeValue::Deferred) {
            ComptimeValue::Deferred
        } else {
            ComptimeValue::Comptime
        }
    }

    fn is_runtime(self) -> bool {
        matches!(self, ComptimeValue::Runtime)
    }
}

#[derive(Debug, Clone)]
struct ComptimeParamInfo {
    name: String,
    is_comptime: bool,
    has_type_var: bool,
}

#[derive(Debug, Clone)]
struct ComptimeCallableSig {
    name: String,
    params: Vec<ComptimeParamInfo>,
    ret_comptime: bool,
}

struct ComptimeCheckResult<'db> {
    diagnostics: Vec<TypeckDiagnostic>,
    obligations: Vec<ComptimeObligation<'db>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ComptimeBindingKey<'db> {
    Param(hir_nameres::ParamId<'db>),
    Let {
        body: FuncBody<'db>,
        stmt: Id<Stmt<'db>>,
    },
    Pattern {
        body: FuncBody<'db>,
        pat: Id<Pat<'db>>,
    },
}

struct ComptimeBodyContext<'db> {
    entry_module: ModuleId<'db>,
    hir_module: Module<'db>,
    body_resolutions: hir_nameres::BodyResolutionMap<'db>,
    item_resolutions: hir_nameres::ItemResolutionFacts<'db>,
    type_vars: Vec<hir_nameres::TypeVarBinding<'db>>,
    pre_typeck_desugar: Vec<BodyPreTypeckDesugarPlan<'db>>,
    evaluability: EvaluabilityCache<'db>,
    /// The body's inferred `let` and pattern types; `None` where only the
    /// obligations are read.
    binding_tys: Option<InferredBindingTys<'db>>,
}

/// The inferred types of a body's `let` statements and pattern names, by
/// which a binding without a `comptime` annotation is of `comptime` type.
struct InferredBindingTys<'db> {
    lets: FxHashMap<(FuncBody<'db>, Id<Stmt<'db>>), Ty<'db>>,
    pats: FxHashMap<(FuncBody<'db>, Id<Pat<'db>>), Ty<'db>>,
}

impl<'db> InferredBindingTys<'db> {
    fn from_result(result: &InferenceResult<'db>) -> Self {
        Self {
            lets: result
                .let_tys
                .iter()
                .map(|entry| ((entry.body, entry.stmt), entry.ty))
                .collect(),
            pats: result
                .pat_tys
                .iter()
                .map(|entry| ((entry.body, entry.pat), entry.ty))
                .collect(),
        }
    }
}

struct ComptimeChecker<'db> {
    db: &'db dyn Db,
    entry_module: ModuleId<'db>,
    hir_module: Module<'db>,
    body_resolutions: hir_nameres::BodyResolutionMap<'db>,
    item_resolutions: hir_nameres::ItemResolutionFacts<'db>,
    type_vars: Vec<hir_nameres::TypeVarBinding<'db>>,
    expr_resolutions: FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), hir_nameres::Resolution<'db>>,
    pre_typeck_desugar: Vec<BodyPreTypeckDesugarPlan<'db>>,
    scopes: Vec<FxHashMap<String, ComptimeBindingKey<'db>>>,
    bindings: FxHashMap<ComptimeBindingKey<'db>, ComptimeValue>,
    /// Bindings of `comptime` type with their names, declarations and why
    /// they are of `comptime` type.
    staged_bindings: FxHashMap<ComptimeBindingKey<'db>, StagedBinding>,
    diagnostics: Vec<TypeckDiagnostic>,
    obligations: Vec<ComptimeObligation<'db>>,
    root_sig: ComptimeCallableSig,
    current_function: String,
    current_return_comptime: bool,
    evaluability: EvaluabilityCache<'db>,
    binding_tys: Option<InferredBindingTys<'db>>,
}

/// A binding of `comptime` type: its name, its declaration and its origin.
type StagedBinding = (String, LabelSpan, ComptimeBindingOrigin);

impl<'db> ComptimeChecker<'db> {
    fn new(
        db: &'db dyn Db,
        context: ComptimeBodyContext<'db>,
        function: FunctionDef<'db>,
        root_sig: ComptimeCallableSig,
    ) -> Self {
        let sig = function.sig(db);
        let expr_resolutions = context
            .body_resolutions
            .exprs
            .iter()
            .map(|entry| ((entry.body, entry.expr), entry.resolution.clone()))
            .collect();
        Self {
            db,
            entry_module: context.entry_module,
            hir_module: context.hir_module,
            body_resolutions: context.body_resolutions,
            item_resolutions: context.item_resolutions,
            type_vars: context.type_vars,
            expr_resolutions,
            pre_typeck_desugar: context.pre_typeck_desugar,
            scopes: vec![FxHashMap::default()],
            bindings: FxHashMap::default(),
            staged_bindings: FxHashMap::default(),
            diagnostics: Vec::new(),
            obligations: Vec::new(),
            current_return_comptime: root_sig.ret_comptime,
            root_sig,
            current_function: ident_text(db, &sig.name),
            evaluability: context.evaluability,
            binding_tys: context.binding_tys,
        }
    }

    fn diagnostic_sources(&self) -> DiagnosticSourceMap<'_, 'db> {
        DiagnosticSourceMap::new(self.db, &self.pre_typeck_desugar)
    }

    fn desugar_view(&self) -> BodyDesugarView<'_, 'db> {
        BodyDesugarView::new(&self.pre_typeck_desugar)
    }

    fn stmt_label_span(&self, body: FuncBody<'db>, stmt: Id<Stmt<'db>>) -> LabelSpan {
        self.diagnostic_sources().stmt_label_span(body, stmt)
    }

    fn expr_label_span(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> LabelSpan {
        self.diagnostic_sources().expr_label_span(body, expr)
    }

    fn check_function(
        mut self,
        function: FunctionDef<'db>,
        body: FuncBody<'db>,
        staged_params: &[Option<ComptimeBindingOrigin>],
    ) -> ComptimeCheckResult<'db> {
        let param_requirements = self
            .root_sig
            .params
            .iter()
            .map(|param| param.is_comptime)
            .collect::<Vec<_>>();
        let (initializers, statements) = body.split_field_initializers(self.db);
        self.check_stmt_sequence(body, initializers);
        self.bind_params(
            body,
            function.sig(self.db).params.atom(),
            &param_requirements,
            staged_params,
        );
        self.check_stmt_sequence(body, statements);
        ComptimeCheckResult {
            diagnostics: self.diagnostics,
            obligations: self.obligations,
        }
    }

    fn bind_params(
        &mut self,
        body: FuncBody<'db>,
        params: &[FuncParam<'db>],
        requirements: &[bool],
        staged: &[Option<ComptimeBindingOrigin>],
    ) {
        for (index, param) in params.iter().enumerate() {
            let Some(name) = param_name(self.db, param).map(str::to_owned) else {
                continue;
            };
            let key = ComptimeBindingKey::Param(hir_nameres::ParamId {
                body,
                index: hir_nameres::ParamIndex::from_usize(index),
            });
            if let Some(origin) = staged.get(index).copied().flatten()
                && let FuncParam::Typed { name: ident, .. } | FuncParam::Untyped { name: ident, .. } =
                    param
            {
                let declaration = LabelSpan::from_span(self.db, ident.span(self.db));
                self.staged_bindings
                    .insert(key, (name.clone(), declaration, origin));
            }
            let value = if requirements.get(index).copied().unwrap_or(false)
                || self.current_return_comptime
            {
                ComptimeValue::Comptime
            } else {
                ComptimeValue::Runtime
            };
            self.bindings.insert(key, value);
            self.add_name(name, key);
        }
    }

    fn check_stmt_sequence(
        &mut self,
        body: FuncBody<'db>,
        stmts: &[Id<Stmt<'db>>],
    ) -> ComptimeValue {
        let mut last = ComptimeValue::Comptime;
        for (index, stmt) in stmts.iter().enumerate() {
            last = self.check_stmt(body, *stmt, index + 1 == stmts.len());
        }
        last
    }

    fn check_stmt(
        &mut self,
        body: FuncBody<'db>,
        stmt_id: Id<Stmt<'db>>,
        is_tail: bool,
    ) -> ComptimeValue {
        match &body.stmts(self.db).get(stmt_id).kind {
            StmtKind::Let {
                comptime,
                name,
                ty,
                init,
            } => {
                let declared_comptime = comptime.is_some()
                    || self.semantic_type_ref_requires_comptime(ty.as_ref().copied());
                // A binding of `comptime` type: annotated `comptime<T>` or
                // marked, of a type known only while compiling (`integer`,
                // `string`), or without annotation and of such a type by
                // its initializer.
                let staged = if comptime.is_some() || self.semantic_type_ref_is_staged(*ty) {
                    Some(ComptimeBindingOrigin::Declared)
                } else if declared_comptime {
                    Some(ComptimeBindingOrigin::ComptimeOnlyType)
                } else if ty.is_none() {
                    self.inferred_let_origin(body, stmt_id)
                } else {
                    None
                };
                let init_value = init
                    .map(|expr| self.classify_expr(body, expr))
                    .unwrap_or(ComptimeValue::Deferred);
                let name_text = ident_text(self.db, name);
                if declared_comptime && let Some(expr) = init {
                    self.obligations.push(ComptimeObligation {
                        body,
                        expr: *expr,
                        kind: ComptimeObligationKind::LetInit {
                            stmt: stmt_id,
                            name: name_text.clone(),
                        },
                    });
                }
                if declared_comptime && init_value.is_runtime() {
                    self.diagnostics.push(TypeckDiagnostic::ComptimeLetRuntime {
                        span: init
                            .map(|expr| self.expr_label_span(body, expr))
                            .unwrap_or_else(|| self.stmt_label_span(body, stmt_id)),
                        name: name_text.clone(),
                    });
                }
                let value = if declared_comptime && !init_value.is_runtime() {
                    ComptimeValue::Comptime
                } else {
                    init_value
                };
                let key = ComptimeBindingKey::Let {
                    body,
                    stmt: stmt_id,
                };
                if let Some(origin) = staged {
                    let declaration = LabelSpan::from_span(self.db, name.span(self.db));
                    self.staged_bindings
                        .insert(key, (name_text.clone(), declaration, origin));
                }
                self.bindings.insert(key, value);
                self.add_name(name_text, key);
                ComptimeValue::Comptime
            }
            StmtKind::Return(expr) => {
                let value = expr
                    .map(|expr| self.classify_expr(body, expr))
                    .unwrap_or(ComptimeValue::Comptime);
                if self.current_return_comptime
                    && let Some(expr) = expr
                {
                    self.obligations.push(ComptimeObligation {
                        body,
                        expr: *expr,
                        kind: ComptimeObligationKind::Return {
                            context: self.current_function.clone(),
                        },
                    });
                }
                let span = expr
                    .map(|expr| self.expr_label_span(body, expr))
                    .unwrap_or_else(|| self.stmt_label_span(body, stmt_id));
                self.check_comptime_return(span, value);
                value
            }
            StmtKind::Expr(expr) => {
                let value = self.classify_expr(body, *expr);
                if is_tail {
                    if self.current_return_comptime {
                        self.obligations.push(ComptimeObligation {
                            body,
                            expr: *expr,
                            kind: ComptimeObligationKind::Return {
                                context: self.current_function.clone(),
                            },
                        });
                    }
                    self.check_comptime_return(self.expr_label_span(body, *expr), value);
                }
                value
            }
            StmtKind::Assign { lhs, rhs, .. } => {
                let rhs_value = self.classify_expr(body, *rhs);
                let span = self.stmt_label_span(body, stmt_id);
                // A refused write leaves the binding's value as it was.
                if self.check_staged_assignment(span, self.assignment_root_key(body, *lhs)) {
                    return rhs_value;
                }
                if let Some(key) = self.binding_key_for_expr(body, *lhs) {
                    self.bindings.insert(key, rhs_value);
                }
                rhs_value
            }
            StmtKind::Match { scrutinees, arms } => {
                let scrutinee_values = scrutinees
                    .iter()
                    .map(|expr| self.classify_expr(body, *expr))
                    .collect::<Vec<_>>();
                for arm in arms {
                    self.push_scope();
                    for (pat, value) in arm.pats.iter().zip(scrutinee_values.iter().copied()) {
                        self.bind_pattern(body, *pat, value);
                    }
                    self.check_stmt_sequence(body, &arm.body);
                    self.pop_scope();
                }
                ComptimeValue::from_any_runtime(&scrutinee_values)
            }
            StmtKind::For {
                init,
                cond,
                post,
                body: for_body,
            } => {
                self.push_scope();
                self.check_stmt_sequence(body, init);
                let cond_value = self.classify_expr(body, *cond);
                self.check_stmt_sequence(body, for_body);
                self.check_stmt_sequence(body, post);
                self.pop_scope();
                cond_value
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let input = if_stmt_match_input(
                    self.desugar_view(),
                    body,
                    stmt_id,
                    *cond,
                    then_body,
                    else_body.as_deref(),
                );
                let cond_value = self.classify_expr(body, input.cond);
                self.push_scope();
                let then_value = self.check_stmt_sequence(body, &input.then_body);
                self.pop_scope();
                let else_value = if let Some(else_body) = input.else_body {
                    self.push_scope();
                    let value = self.check_stmt_sequence(body, &else_body);
                    self.pop_scope();
                    value
                } else {
                    ComptimeValue::Comptime
                };
                ComptimeValue::from_any_runtime(&[cond_value, then_value, else_value])
            }
            StmtKind::Block { body: block } => {
                self.push_scope();
                let value = self.check_stmt_sequence(body, block);
                self.pop_scope();
                value
            }
            StmtKind::Assembly { body: yul } => {
                self.check_assembly_assignments(yul);
                ComptimeValue::Deferred
            }
            StmtKind::Break | StmtKind::Continue => ComptimeValue::Deferred,
            StmtKind::Error => ComptimeValue::Deferred,
        }
    }

    fn classify_expr(&mut self, body: FuncBody<'db>, expr_id: Id<Expr<'db>>) -> ComptimeValue {
        match &body.exprs(self.db).get(expr_id).kind {
            ExprKind::Lit(_) | ExprKind::Proxy { .. } => ComptimeValue::Comptime,
            ExprKind::Ident(name) => match self.expr_resolution(body, expr_id) {
                // A constructor or a function named without arguments.
                Some(
                    hir_nameres::Resolution::Ctor { .. }
                    | hir_nameres::Resolution::Def {
                        kind: hir_nameres::DefResolutionKind::Function,
                        ..
                    },
                ) => ComptimeValue::Comptime,
                // Contract storage is read when the contract runs.
                Some(hir_nameres::Resolution::Field(_)) => ComptimeValue::Runtime,
                resolution => resolution
                    .and_then(|resolution| self.value_for_resolution(resolution))
                    .unwrap_or_else(|| self.lookup_name((*name.atom()).text(self.db))),
            },
            ExprKind::DotCtor { args, .. } | ExprKind::Tuple(args) => {
                ComptimeValue::from_all(args.iter().map(|arg| self.classify_expr(body, *arg)))
            }
            ExprKind::Array(elems) => {
                for elem in elems {
                    self.classify_expr(body, *elem);
                }
                ComptimeValue::Runtime
            }
            ExprKind::NewArray { len, .. } => {
                self.classify_expr(body, *len);
                ComptimeValue::Runtime
            }
            ExprKind::Lambda {
                params,
                ret,
                body: lambda_body,
            } => {
                self.check_lambda(*lambda_body, params.atom(), *ret);
                ComptimeValue::Comptime
            }
            ExprKind::BinOp { lhs, rhs, .. } => ComptimeValue::from_all([
                self.classify_expr(body, *lhs),
                self.classify_expr(body, *rhs),
            ]),
            ExprKind::Index { base, index } => ComptimeValue::from_all([
                self.classify_expr(body, *base),
                self.classify_expr(body, *index),
            ]),
            ExprKind::Slice { base, start, end } => ComptimeValue::from_all(
                std::iter::once(*base)
                    .chain(*start)
                    .chain(*end)
                    .map(|expr| self.classify_expr(body, expr)),
            ),
            ExprKind::Call { callee, args } => self.classify_call(body, expr_id, *callee, args),
            ExprKind::Field { base, .. } => {
                let resolution = self.expr_resolution(body, expr_id);
                if matches!(resolution, Some(hir_nameres::Resolution::Ctor { .. })) {
                    // A constructor named without arguments (`E.B`).
                    ComptimeValue::Comptime
                } else if matches!(resolution, Some(hir_nameres::Resolution::Field(_))) {
                    ComptimeValue::Runtime
                } else if resolution.is_some() {
                    ComptimeValue::Deferred
                } else {
                    self.classify_expr(body, *base)
                }
            }
            ExprKind::TypeAnnot { expr, .. } => self.classify_expr(body, *expr),
            ExprKind::UnaryOp { expr, .. } => self.classify_expr(body, *expr),
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let input = if_expr_match_input(
                    self.desugar_view(),
                    body,
                    expr_id,
                    *cond,
                    *then_expr,
                    *else_expr,
                );
                ComptimeValue::from_all([
                    self.classify_expr(body, input.cond),
                    self.classify_expr(body, input.then_expr),
                    self.classify_expr(body, input.else_expr),
                ])
            }
            ExprKind::Error => ComptimeValue::Deferred,
        }
    }

    fn classify_call(
        &mut self,
        body: FuncBody<'db>,
        call_expr: Id<Expr<'db>>,
        callee: Id<Expr<'db>>,
        args: &[Id<Expr<'db>>],
    ) -> ComptimeValue {
        let logical_args = ufcs_logical_args(self.db, &self.expr_resolutions, body, callee, args);
        let arg_values = logical_args
            .iter()
            .map(|arg| self.classify_expr(body, *arg))
            .collect::<Vec<_>>();
        let callee_resolution = self.expr_resolution(body, callee).cloned();
        // A data constructor's value is known exactly when all its arguments
        // are, and runtime when one of them is.
        if matches!(
            callee_resolution,
            Some(hir_nameres::Resolution::Ctor { .. })
        ) {
            return ComptimeValue::from_all(arg_values);
        }
        if let Some(sig) = callee_resolution
            .as_ref()
            .and_then(|resolution| self.callable_sig_for_resolution(resolution))
        {
            // Frontend C3 defers these checks: do not inspect
            // function or instance bodies here. Purity/runtime checks are carried
            // by comptime obligations for selected-evidence specialization.
            let skip_runtime_arg_diagnostics = sig
                .params
                .iter()
                .any(|param| param.is_comptime && param.has_type_var);
            for ((arg, arg_value), param) in logical_args
                .iter()
                .zip(arg_values.iter().copied())
                .zip(sig.params.iter())
            {
                if param.is_comptime {
                    self.obligations.push(ComptimeObligation {
                        body,
                        expr: *arg,
                        kind: ComptimeObligationKind::CallParam {
                            call_expr,
                            callee_expr: callee,
                            function: sig.name.clone(),
                            param: param.name.clone(),
                        },
                    });
                }
                if param.is_comptime && arg_value.is_runtime() && !skip_runtime_arg_diagnostics {
                    self.diagnostics
                        .push(TypeckDiagnostic::RuntimeToComptimeParam {
                            span: self.expr_label_span(body, *arg),
                            function: sig.name.clone(),
                            param: param.name.clone(),
                        });
                }
            }
            if !sig.ret_comptime {
                // The call is known while compiling when its arguments
                // are and the evaluator can reduce its callee. Trait methods and
                // builtins are read optimistically: what the evaluator cannot
                // reduce among them is reported when it runs.
                let evaluable = match callee_resolution.as_ref() {
                    Some(hir_nameres::Resolution::Def {
                        def,
                        kind: hir_nameres::DefResolutionKind::Function,
                    }) => self.function_is_evaluable(*def),
                    _ => true,
                };
                return if evaluable {
                    ComptimeValue::from_all(arg_values)
                } else {
                    ComptimeValue::Runtime
                };
            }
            // Every parameter of a function with a `comptime` result is read
            // while compiling: a runtime argument is refused at the call, as at
            // a `comptime` parameter.
            for ((arg, arg_value), param) in logical_args
                .iter()
                .zip(arg_values.iter().copied())
                .zip(sig.params.iter())
            {
                if arg_value.is_runtime() && !param.is_comptime {
                    self.diagnostics
                        .push(TypeckDiagnostic::RuntimeToComptimeResultArg {
                            span: self.expr_label_span(body, *arg),
                            function: sig.name.clone(),
                            param: param.name.clone(),
                        });
                }
            }
            // The result is a `comptime` value: a runtime argument is reported
            // above, at the call, not again where the result is used.
            ComptimeValue::from_all(arg_values.into_iter().filter(|value| !value.is_runtime()))
        } else {
            // A closure or a builtin without a signature: known when the
            // callee and the arguments are.
            let callee_value = self.classify_expr(body, callee);
            ComptimeValue::from_all(arg_values.into_iter().chain([callee_value]))
        }
    }

    /// Whether the evaluator can reduce a call of `def` with known
    /// arguments. The least fixpoint over the functions `def` reaches by
    /// direct calls: a function is evaluable when its own body is
    /// ([`EvaluabilityFacts::local`]) and so is each of its direct callees, a
    /// call of itself allowed. Mutual recursion is therefore not evaluable,
    /// as in the evaluator's own fixpoint.
    fn function_is_evaluable(&self, def: DefId<'db>) -> bool {
        if let Some(verdict) = self.evaluability.borrow().verdicts.get(&def) {
            return *verdict;
        }
        let mut reached = vec![def];
        let mut seen = FxHashSet::from_iter([def]);
        let mut next = 0;
        while let Some(function) = reached.get(next).copied() {
            next += 1;
            for callee in self.evaluability_facts(function).callees {
                if seen.insert(callee) {
                    reached.push(callee);
                }
            }
        }
        let mut evaluable = FxHashSet::default();
        loop {
            let before = evaluable.len();
            let tables = self.evaluability.borrow();
            for function in &reached {
                if evaluable.contains(function) {
                    continue;
                }
                let facts = &tables.facts[function];
                if facts.local
                    && facts
                        .callees
                        .iter()
                        .all(|callee| callee == function || evaluable.contains(callee))
                {
                    evaluable.insert(*function);
                }
            }
            if evaluable.len() == before {
                break;
            }
        }
        let verdict = evaluable.contains(&def);
        self.evaluability.borrow_mut().verdicts.insert(def, verdict);
        verdict
    }

    fn evaluability_facts(&self, def: DefId<'db>) -> EvaluabilityFacts<'db> {
        if let Some(facts) = self.evaluability.borrow().facts.get(&def) {
            return facts.clone();
        }
        // A function whose body cannot be read is read optimistically.
        let facts = function_evaluability_facts(self.db, self.entry_module, def).unwrap_or(
            EvaluabilityFacts {
                local: true,
                callees: Vec::new(),
            },
        );
        self.evaluability
            .borrow_mut()
            .facts
            .insert(def, facts.clone());
        facts
    }

    fn check_lambda(
        &mut self,
        lambda_body: FuncBody<'db>,
        params: &[FuncParam<'db>],
        ret: Option<TypeRef<'db>>,
    ) {
        let param_requirements = params
            .iter()
            .map(|param| match param {
                FuncParam::Typed { comptime, ty, .. } => {
                    comptime.is_some() || self.semantic_type_ref_requires_comptime(Some(*ty))
                }
                FuncParam::Untyped { comptime, .. } => comptime.is_some(),
                FuncParam::Error { .. } => false,
            })
            .collect::<Vec<_>>();
        let staged = params
            .iter()
            .map(|param| match param {
                FuncParam::Typed { comptime, ty, .. }
                    if comptime.is_some() || self.semantic_type_ref_is_staged(Some(*ty)) =>
                {
                    Some(ComptimeBindingOrigin::Declared)
                }
                FuncParam::Typed { ty, .. }
                    if self.semantic_type_ref_requires_comptime(Some(*ty)) =>
                {
                    Some(ComptimeBindingOrigin::ComptimeOnlyType)
                }
                FuncParam::Untyped {
                    comptime: Some(_), ..
                } => Some(ComptimeBindingOrigin::Declared),
                FuncParam::Typed { .. } | FuncParam::Untyped { .. } | FuncParam::Error { .. } => {
                    None
                }
            })
            .collect::<Vec<_>>();
        let return_requirement = self.semantic_type_ref_requires_comptime(ret);
        let previous_function = std::mem::replace(&mut self.current_function, "lambda".to_owned());
        let previous_return =
            std::mem::replace(&mut self.current_return_comptime, return_requirement);
        self.push_scope();
        self.bind_params(lambda_body, params, &param_requirements, &staged);
        self.check_stmt_sequence(lambda_body, lambda_body.top_level_stmts(self.db));
        self.pop_scope();
        self.current_function = previous_function;
        self.current_return_comptime = previous_return;
    }

    fn semantic_type_ref_requires_comptime(&self, ty: Option<TypeRef<'db>>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        let lowerer = TypeLowering::from_body_resolutions(
            self.db,
            &self.body_resolutions,
            BinderEnv::from_type_vars(&self.type_vars),
        );
        let lowered = lowerer.lower_type(ty);
        let mut normalizer = AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
        ty_requires_comptime(self.db, normalizer.normalize_ty(lowered))
    }

    /// Whether an annotation is `comptime<T>`, also through an alias.
    fn semantic_type_ref_is_staged(&self, ty: Option<TypeRef<'db>>) -> bool {
        let Some(ty) = ty else {
            return false;
        };
        let lowerer = TypeLowering::from_body_resolutions(
            self.db,
            &self.body_resolutions,
            BinderEnv::from_type_vars(&self.type_vars),
        );
        let lowered = lowerer.lower_type(ty);
        let mut normalizer = AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
        matches!(
            normalizer.normalize_ty(lowered).kind(self.db),
            TyKind::Comptime(_)
        )
    }

    /// Why a `let` without annotation is of `comptime` type, by its inferred
    /// type: `comptime<T>` from its initializer, or a type known only while
    /// compiling.
    fn inferred_let_origin(
        &self,
        body: FuncBody<'db>,
        stmt: Id<Stmt<'db>>,
    ) -> Option<ComptimeBindingOrigin> {
        let ty = *self.binding_tys.as_ref()?.lets.get(&(body, stmt))?;
        let ty = self.normalize_ty(ty);
        if matches!(ty.kind(self.db), TyKind::Comptime(_)) {
            Some(ComptimeBindingOrigin::Initializer)
        } else if ty_requires_comptime(self.db, ty) {
            Some(ComptimeBindingOrigin::ComptimeOnlyType)
        } else {
            None
        }
    }

    /// Whether a pattern name is of `comptime` type: bound over a scrutinee
    /// of `comptime` type (inference gives it `comptime<F>`).
    fn pattern_is_staged(&self, body: FuncBody<'db>, pat: Id<Pat<'db>>) -> bool {
        self.binding_tys
            .as_ref()
            .and_then(|tys| tys.pats.get(&(body, pat)))
            .is_some_and(|ty| matches!(self.normalize_ty(*ty).kind(self.db), TyKind::Comptime(_)))
    }

    fn normalize_ty(&self, ty: Ty<'db>) -> Ty<'db> {
        let mut normalizer = AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
        normalizer.normalize_ty(ty)
    }

    /// The binding an assignment's place is rooted at, through field
    /// projections at any depth.
    fn assignment_root_key(
        &self,
        body: FuncBody<'db>,
        mut place: Id<Expr<'db>>,
    ) -> Option<ComptimeBindingKey<'db>> {
        while let ExprKind::Field { base, .. } = body.exprs(self.db).get(place).kind {
            place = base;
        }
        self.binding_key_for_expr(body, place)
    }

    /// A binding of `comptime` type names a value known while compiling:
    /// an assignment to it, or to a field of it, is refused.
    fn check_staged_assignment(
        &mut self,
        span: LabelSpan,
        key: Option<ComptimeBindingKey<'db>>,
    ) -> bool {
        let Some((name, declaration, origin)) = key.and_then(|key| self.staged_bindings.get(&key))
        else {
            return false;
        };
        self.diagnostics.push(TypeckDiagnostic::ComptimeAssignment {
            span,
            declaration: declaration.clone(),
            name: name.clone(),
            origin: *origin,
        });
        true
    }

    fn check_assembly_assignments(&mut self, stmts: &[YulStmt<'db>]) {
        for stmt in stmts {
            match &stmt.kind {
                YulStmtKind::Assign { names, .. } => {
                    for name in names {
                        let key = self
                            .body_resolutions
                            .assembly
                            .iter()
                            .find(|occurrence| occurrence.reference() == *name)
                            .and_then(|occurrence| {
                                self.binding_key_for_resolution(&occurrence.resolution)
                            });
                        let span = LabelSpan::from_span(self.db, stmt.span);
                        self.check_staged_assignment(span, key);
                    }
                }
                YulStmtKind::Block(body) | YulStmtKind::If { body, .. } => {
                    self.check_assembly_assignments(body);
                }
                YulStmtKind::For {
                    init, post, body, ..
                } => {
                    self.check_assembly_assignments(init);
                    self.check_assembly_assignments(body);
                    self.check_assembly_assignments(post);
                }
                YulStmtKind::Switch { cases, default, .. } => {
                    for branch in cases.iter().map(|case| &case.body).chain(default) {
                        self.check_assembly_assignments(branch);
                    }
                }
                // A Yul function cannot name the enclosing source locals.
                YulStmtKind::FunctionDef { .. }
                | YulStmtKind::Let { .. }
                | YulStmtKind::Expr(_)
                | YulStmtKind::Leave
                | YulStmtKind::Break
                | YulStmtKind::Continue
                | YulStmtKind::Error => {}
            }
        }
    }

    fn check_comptime_return(&mut self, span: LabelSpan, value: ComptimeValue) {
        if self.current_return_comptime && value.is_runtime() {
            self.diagnostics
                .push(TypeckDiagnostic::ComptimeReturnRuntime {
                    span,
                    context: self.current_function.clone(),
                });
        }
    }

    fn bind_pattern(&mut self, body: FuncBody<'db>, pat: Id<Pat<'db>>, value: ComptimeValue) {
        match &body.pats(self.db).get(pat).kind {
            PatKind::Var(name) => {
                let key = ComptimeBindingKey::Pattern { body, pat };
                if self.pattern_is_staged(body, pat) {
                    let declaration = LabelSpan::from_span(self.db, name.span(self.db));
                    self.staged_bindings.insert(
                        key,
                        (
                            ident_text(self.db, name),
                            declaration,
                            ComptimeBindingOrigin::Pattern,
                        ),
                    );
                }
                self.bindings.insert(key, value);
                self.add_name(ident_text(self.db, name), key);
            }
            PatKind::Ctor { args, .. } => {
                for arg in args {
                    self.bind_pattern(body, *arg, value);
                }
            }
            PatKind::Tuple { elems } => {
                for elem in elems {
                    self.bind_pattern(body, *elem, value);
                }
            }
            PatKind::ComptimeLabel { expr, .. } => {
                self.classify_expr(body, *expr);
                self.obligations.push(ComptimeObligation {
                    body,
                    expr: *expr,
                    kind: ComptimeObligationKind::PatternLabel { pat },
                });
            }
            PatKind::Wildcard | PatKind::Lit(_) | PatKind::Error => {}
        }
    }

    fn binding_key_for_expr(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> Option<ComptimeBindingKey<'db>> {
        self.binding_key_for_resolution(self.expr_resolution(body, expr)?)
    }

    fn binding_key_for_resolution(
        &self,
        resolution: &hir_nameres::Resolution<'db>,
    ) -> Option<ComptimeBindingKey<'db>> {
        match resolution {
            hir_nameres::Resolution::Param(param) => Some(ComptimeBindingKey::Param(*param)),
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt }) => {
                Some(ComptimeBindingKey::Let {
                    body: *body,
                    stmt: *stmt,
                })
            }
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern { body, pat }) => {
                Some(ComptimeBindingKey::Pattern {
                    body: *body,
                    pat: *pat,
                })
            }
            _ => None,
        }
    }

    fn value_for_resolution(
        &self,
        resolution: &hir_nameres::Resolution<'db>,
    ) -> Option<ComptimeValue> {
        let key = match resolution {
            hir_nameres::Resolution::Param(param) => ComptimeBindingKey::Param(*param),
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt }) => {
                ComptimeBindingKey::Let {
                    body: *body,
                    stmt: *stmt,
                }
            }
            hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern { body, pat }) => {
                ComptimeBindingKey::Pattern {
                    body: *body,
                    pat: *pat,
                }
            }
            _ => return None,
        };
        Some(
            self.bindings
                .get(&key)
                .copied()
                .unwrap_or(ComptimeValue::Deferred),
        )
    }

    fn callable_sig_for_resolution(
        &self,
        resolution: &hir_nameres::Resolution<'db>,
    ) -> Option<ComptimeCallableSig> {
        match resolution {
            hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Function,
            } => {
                let function = self.function_info(*def)?;
                let scheme = function_scheme_for_entry(self.db, self.entry_module, *def)?;
                callable_sig_from_semantic_scheme(self.db, function.function.sig(self.db), scheme)
            }
            hir_nameres::Resolution::ClassMethod { class, name } => {
                self.class_method_sig(*class, name)
            }
            hir_nameres::Resolution::Builtin(kind) => builtin_comptime_sig(*kind),
            _ => None,
        }
    }

    fn function_info(&self, def: DefId<'db>) -> Option<FunctionLookup<'db>> {
        let module = module_for_def(self.db, self.entry_module, def)
            .and_then(|module| module_hir(self.db, module))
            .unwrap_or(self.hir_module);
        find_function_info(self.db, module, def)
    }

    fn class_method_sig(&self, class: DefId<'db>, name: &str) -> Option<ComptimeCallableSig> {
        let module = module_for_def(self.db, self.entry_module, class)
            .and_then(|module| module_hir(self.db, module))
            .unwrap_or(self.hir_module);
        let class_info = find_class_info(self.db, module, class)?;
        let method = class_info
            .class
            .methods(self.db)
            .iter()
            .find(|method| ident_text(self.db, &method.name) == name)?;
        let scheme =
            class_method_scheme_for_entry(self.db, self.entry_module, class, name.to_owned())?;
        let mut sig = callable_sig_from_semantic_scheme(self.db, method, scheme)?;
        let class_name = class.name(self.db).unwrap_or_else(|| "trait".to_owned());
        sig.name = format!("{class_name}.{name}");
        Some(sig)
    }

    fn expr_resolution(
        &self,
        body: FuncBody<'db>,
        expr: Id<Expr<'db>>,
    ) -> Option<&hir_nameres::Resolution<'db>> {
        self.expr_resolutions.get(&(body, expr))
    }

    fn lookup_name(&self, name: &str) -> ComptimeValue {
        self.lookup_key(name)
            .and_then(|key| self.bindings.get(&key).copied())
            .unwrap_or(ComptimeValue::Deferred)
    }

    fn lookup_key(&self, name: &str) -> Option<ComptimeBindingKey<'db>> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
    }

    fn add_name(&mut self, name: String, key: ComptimeBindingKey<'db>) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, key);
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(FxHashMap::default());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
}

/// The evaluability facts of one function's own body (see [`EvaluabilityFacts`]).
/// Each form mirrors one of the evaluator's: a loop (`for`, `while`) is not
/// run; contract storage is not known while compiling; assembly is run only
/// when [`crate::comptime_eval::asm_is_interpretable`] accepts it with memory;
/// a root std intrinsic is folded as [`crate::comptime_eval`] lists. A call in
/// an expression statement (a reverting guard such as `panic(0x11)`) does not
/// need its callee evaluable, as in the evaluator's inlining. Closure calls,
/// trait methods and builtins are read optimistically.
fn function_evaluability_facts<'db>(
    db: &'db dyn Db,
    entry_module: ModuleId<'db>,
    def: DefId<'db>,
) -> Option<EvaluabilityFacts<'db>> {
    if let Some(name) = def.name(db)
        && let Some(evaluable) = crate::comptime_eval::std_intrinsic_is_evaluable(&name)
        && crate::is_canonical_std_def_named(db, def, &name)
    {
        return Some(EvaluabilityFacts {
            local: evaluable,
            callees: Vec::new(),
        });
    }
    let module_id = module_for_def(db, entry_module, def)?;
    let module = module_hir(db, module_id)?;
    let info = find_function_info(db, module, def)?;
    let body = info.function.body(db)?;
    let env = nameres::module_env(db, module_id);
    let body_map = body_resolution_for_function_with_imports(db, module, &info, Some(&env))?;
    if !body_map.diagnostics.is_empty() {
        return None;
    }
    let resolutions = body_map
        .exprs
        .iter()
        .filter(|entry| entry.body == body)
        .map(|entry| (entry.expr, &entry.resolution))
        .collect::<FxHashMap<_, _>>();
    let exprs = body.exprs(db);
    let mut facts = EvaluabilityFacts {
        local: true,
        callees: Vec::new(),
    };
    let mut statement_calls = FxHashSet::default();
    for (_, stmt) in body.stmts(db).iter() {
        match &stmt.kind {
            StmtKind::For { .. } => facts.local = false,
            StmtKind::Assembly { body: yul } => {
                if !crate::comptime_eval::asm_is_interpretable(db, yul, true) {
                    facts.local = false;
                }
            }
            StmtKind::Expr(expr) => {
                if matches!(exprs.get(*expr).kind, ExprKind::Call { .. }) {
                    statement_calls.insert(*expr);
                }
            }
            StmtKind::Let { .. }
            | StmtKind::Return(_)
            | StmtKind::Assign { .. }
            | StmtKind::Match { .. }
            | StmtKind::If { .. }
            | StmtKind::Block { .. }
            | StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Error => {}
        }
    }
    for (expr_id, expr) in exprs.iter() {
        match &expr.kind {
            ExprKind::Ident(_) | ExprKind::Field { .. }
                if matches!(
                    resolutions.get(&expr_id),
                    Some(hir_nameres::Resolution::Field(_))
                ) =>
            {
                facts.local = false;
            }
            ExprKind::Call { callee, .. } if !statement_calls.contains(&expr_id) => {
                if let Some(hir_nameres::Resolution::Def {
                    def: callee,
                    kind: hir_nameres::DefResolutionKind::Function,
                }) = resolutions.get(callee)
                    && !facts.callees.contains(callee)
                {
                    facts.callees.push(*callee);
                }
            }
            _ => {}
        }
    }
    Some(facts)
}

fn callable_sig_from_semantic_scheme<'db>(
    db: &'db dyn Db,
    sig: &FuncSig<'db>,
    scheme: TyScheme<'db>,
) -> Option<ComptimeCallableSig> {
    let TyKind::Function { params, ret } = scheme.body(db).ty(db).kind(db) else {
        return None;
    };
    if params.len() != sig.params.atom().len() {
        return None;
    }
    Some(ComptimeCallableSig {
        name: ident_text(db, &sig.name),
        params: sig
            .params
            .atom()
            .iter()
            .zip(params)
            .enumerate()
            .map(|(index, (param, ty))| ComptimeParamInfo {
                name: param_name(db, param)
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("arg{index}")),
                is_comptime: ty_requires_comptime(db, *ty),
                has_type_var: ty_mentions_bound_var(db, *ty),
            })
            .collect(),
        ret_comptime: ty_requires_comptime(db, *ret),
    })
}

fn builtin_comptime_sig(kind: hir_nameres::BuiltinKind) -> Option<ComptimeCallableSig> {
    use hir_nameres::{BuiltinClassMethod, BuiltinFunction, BuiltinKind};
    let sig = match kind {
        BuiltinKind::Function(BuiltinFunction::WordToInteger) => ComptimeCallableSig {
            name: "wordToInteger".to_owned(),
            params: vec![ComptimeParamInfo {
                name: "x".to_owned(),
                is_comptime: false,
                has_type_var: false,
            }],
            ret_comptime: true,
        },
        BuiltinKind::Function(BuiltinFunction::WordFromInteger) => ComptimeCallableSig {
            name: "wordFromInteger".to_owned(),
            params: vec![ComptimeParamInfo {
                name: "x".to_owned(),
                is_comptime: true,
                has_type_var: false,
            }],
            ret_comptime: true,
        },
        BuiltinKind::Function(
            BuiltinFunction::IntegerAdd
            | BuiltinFunction::IntegerSub
            | BuiltinFunction::IntegerMul
            | BuiltinFunction::IntegerLt
            | BuiltinFunction::IntegerEq,
        ) => ComptimeCallableSig {
            name: "integer primitive".to_owned(),
            params: vec![
                ComptimeParamInfo {
                    name: "lhs".to_owned(),
                    is_comptime: true,
                    has_type_var: false,
                },
                ComptimeParamInfo {
                    name: "rhs".to_owned(),
                    is_comptime: true,
                    has_type_var: false,
                },
            ],
            ret_comptime: true,
        },
        BuiltinKind::ClassMethod(BuiltinClassMethod::IntFromInteger) => ComptimeCallableSig {
            name: "Int.fromInteger".to_owned(),
            params: vec![ComptimeParamInfo {
                name: "x".to_owned(),
                is_comptime: true,
                has_type_var: false,
            }],
            ret_comptime: true,
        },
        BuiltinKind::ClassMethod(BuiltinClassMethod::StrFromString) => ComptimeCallableSig {
            name: "Str.fromString".to_owned(),
            params: vec![ComptimeParamInfo {
                name: "s".to_owned(),
                is_comptime: true,
                has_type_var: false,
            }],
            ret_comptime: false,
        },
        BuiltinKind::Function(BuiltinFunction::PrimAddWord | BuiltinFunction::PrimEqWord)
        | BuiltinKind::Function(BuiltinFunction::Invoke)
        | BuiltinKind::ClassMethod(BuiltinClassMethod::InvokableInvoke)
        | BuiltinKind::Constructor(_)
        | BuiltinKind::Type(_)
        | BuiltinKind::Class(_) => return None,
    };
    Some(sig)
}

pub(super) fn infer_ty_requires_comptime<'db>(db: &'db dyn Db, ty: &InferTy<'db>) -> bool {
    match ty {
        InferTy::Comptime(_) => true,
        InferTy::Named { ctor, args } => args.is_empty() && ty_ctor_is_comptime_only(db, *ctor),
        _ => false,
    }
}

pub(super) fn ty_requires_comptime<'db>(db: &'db dyn Db, ty: Ty<'db>) -> bool {
    match ty.kind(db) {
        TyKind::Comptime(_) => true,
        TyKind::Named { ctor, args } => args.is_empty() && ty_ctor_is_comptime_only(db, *ctor),
        _ => false,
    }
}

fn ty_ctor_is_comptime_only<'db>(db: &'db dyn Db, ctor: TyCtor<'db>) -> bool {
    match ctor {
        TyCtor::Builtin(BuiltinTyCtor::String | BuiltinTyCtor::Integer) => true,
        TyCtor::User(user) if matches!(user.kind, UserTyCtorKind::Adt) => {
            let Some(name) = user.def.name(db) else {
                return false;
            };
            matches!(name.as_str(), "string" | "integer")
                && crate::support::is_canonical_std_def_named(db, user.def, &name)
        }
        TyCtor::Builtin(_) | TyCtor::User(_) => false,
    }
}

fn ty_mentions_bound_var(db: &dyn HirDb, ty: Ty<'_>) -> bool {
    match ty.kind(db) {
        TyKind::BoundVar(_) => true,
        TyKind::Named { args, .. } | TyKind::Tuple(args) => {
            args.iter().any(|arg| ty_mentions_bound_var(db, *arg))
        }
        TyKind::Function { params, ret } => {
            params.iter().any(|param| ty_mentions_bound_var(db, *param))
                || ty_mentions_bound_var(db, *ret)
        }
        TyKind::Comptime(inner) => ty_mentions_bound_var(db, *inner),
        TyKind::Error | TyKind::Unknown => false,
    }
}

impl<'db> TypeckDiagnosticCollector<'db> {
    pub(super) fn item(
        &mut self,
        item: Item<'db>,
        enclosing_contract: Option<DefId<'db>>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        match item {
            Item::FunctionDef(function) => {
                self.function(
                    function,
                    enclosing_contract,
                    inherited_type_vars,
                    &[],
                    SignatureRequirement::TopLevel,
                );
            }
            Item::InstanceDef(instance) => {
                let mut inherited = inherited_type_vars.to_vec();
                inherited.extend(type_var_bindings(
                    instance.def_id_value(self.db),
                    instance.type_var_elems(self.db),
                ));
                let instance_lowerer = TypeLowering::from_item_resolutions(
                    self.db,
                    &self.item_resolutions,
                    BinderEnv::from_type_vars(&inherited),
                );
                let mut normalizer =
                    AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
                let mut instance_givens = instance
                    .preds(self.db)
                    .iter()
                    .map(|pred| normalizer.normalize_pred(instance_lowerer.lower_pred(*pred)))
                    .collect::<Vec<_>>();
                let head =
                    normalizer.normalize_pred(instance_lowerer.lower_pred(instance.head(self.db)));
                instance_givens.extend(crate::direct_superclass_predicates(
                    self.db,
                    self.trait_env.base(self.db),
                    head,
                ));
                self.diagnostics.extend(
                    normalizer
                        .take_errors()
                        .into_iter()
                        .map(alias_error_to_diagnostic)
                        .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
                );
                self.extend_lowering_diagnostics(&instance_lowerer);
                for method in instance.methods(self.db) {
                    self.function(
                        *method,
                        enclosing_contract,
                        &inherited,
                        &instance_givens,
                        SignatureRequirement::Method,
                    );
                }
            }
            Item::ClassDef(class) => {
                self.class_signature_items(class, inherited_type_vars);
                for method in class.methods(self.db) {
                    self.require_complete_method_signature(method);
                }
            }
            Item::ContractDef(contract) => {
                let mut inherited = inherited_type_vars.to_vec();
                inherited.extend(type_var_bindings(
                    contract.def_id_value(self.db),
                    contract.ty_param_elems(self.db),
                ));
                self.contract_field_declarations(contract, &inherited);
                for item in contract.items(self.db) {
                    match *item {
                        ContractItem::FunctionDef(function) => self.function(
                            function,
                            Some(contract.def_id_value(self.db)),
                            &inherited,
                            &[],
                            SignatureRequirement::TopLevel,
                        ),
                        ContractItem::TypeAlias(alias) => {
                            self.type_alias_signature(alias, &inherited);
                        }
                        ContractItem::AdtDef(adt) => {
                            self.adt_signature(adt, &inherited);
                        }
                        ContractItem::Error { .. } => {}
                    }
                }
            }
            Item::TypeAlias(alias) => self.type_alias_signature(alias, inherited_type_vars),
            Item::AdtDef(adt) => self.adt_signature(adt, inherited_type_vars),
            Item::Import(_) | Item::Export(_) | Item::Pragma(_) | Item::Error { .. } => {}
        }
    }

    fn type_alias_signature(
        &mut self,
        alias: TypeAlias<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        let mut type_vars = inherited_type_vars.to_vec();
        type_vars.extend(type_var_bindings(
            alias.def_id_value(self.db),
            alias.ty_param_elems(self.db),
        ));
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            &self.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        lowerer.lower_type_alias(alias);
        self.extend_lowering_diagnostics(&lowerer);
    }

    fn adt_signature(
        &mut self,
        adt: AdtDef<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        let mut type_vars = inherited_type_vars.to_vec();
        type_vars.extend(type_var_bindings(
            adt.def_id_value(self.db),
            adt.ty_param_elems(self.db),
        ));
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            &self.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        for ctor in adt.ctors(self.db) {
            lowerer.lower_adt_ctor(adt, ctor);
            self.comptime_fields(&lowerer, ctor);
        }
        self.extend_lowering_diagnostics(&lowerer);
    }

    /// A field whose declared type is `comptime<T>` at its top, also through
    /// an alias, is refused at its declaration (`SC0258`): a value is known
    /// while compiling as a whole. `comptime<T>` inside a type argument is
    /// not a field's stage and is left alone.
    fn comptime_fields(&mut self, lowerer: &TypeLowering<'db>, ctor: &AdtCtor<'db>) {
        let fields = *ctor.fields.atom();
        let field_refs = match (ctor.field_count, fields.kind(self.db)) {
            (0, _) => Vec::new(),
            (1, _) => vec![fields],
            (_, TypeRefKind::Tuple { elems }) => elems.atom().clone(),
            _ => Vec::new(),
        };
        for (index, field_ref) in field_refs.into_iter().enumerate() {
            let lowered = lowerer.lower_type(field_ref);
            let mut normalizer =
                AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
            if !matches!(
                normalizer.normalize_ty(lowered).kind(self.db),
                TyKind::Comptime(_)
            ) {
                continue;
            }
            let field = match ctor.field_names.as_ref().and_then(|names| names.get(index)) {
                Some(name) => format!("field `{}`", (*name.atom()).text(self.db)),
                None => format!(
                    "argument {} of constructor `{}`",
                    index + 1,
                    (*ctor.name.atom()).text(self.db)
                ),
            };
            self.diagnostics.push(AnyDiagnostic::Typeck(
                TypeckDiagnostic::ComptimeField {
                    span: LabelSpan::from_span(self.db, field_ref.span(self.db)),
                    field,
                }
                .lower(),
            ));
        }
    }

    fn class_signature_items(
        &mut self,
        class: ClassDef<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        let mut type_vars = inherited_type_vars.to_vec();
        type_vars.extend(type_var_bindings(
            class.def_id_value(self.db),
            class.type_var_elems(self.db),
        ));
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            &self.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        lowerer.lower_pred(class.head(self.db));
        for pred in class.super_preds(self.db) {
            lowerer.lower_pred(*pred);
        }
        self.extend_lowering_diagnostics(&lowerer);
        for method in class.methods(self.db) {
            let mut method_type_vars = type_vars.clone();
            method_type_vars.extend(hir_nameres::type_var_bindings_from(
                class.def_id_value(self.db),
                class.type_var_elems(self.db).len() as u32,
                &method.type_vars,
            ));
            let method_lowerer = TypeLowering::from_item_resolutions(
                self.db,
                &self.item_resolutions,
                BinderEnv::from_type_vars(&method_type_vars),
            );
            method_lowerer.lower_class_method(class, method);
            self.extend_lowering_diagnostics(&method_lowerer);
        }
    }

    fn function(
        &mut self,
        function: FunctionDef<'db>,
        enclosing_contract: Option<DefId<'db>>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
        extra_givens: &[Pred<'db>],
        signature_requirement: SignatureRequirement,
    ) {
        let sig = function.sig(self.db);
        if matches!(function.kind(self.db), FuncKind::Function) {
            let complete = match signature_requirement {
                SignatureRequirement::TopLevel => self.require_complete_signature(sig),
                SignatureRequirement::Method => self.require_complete_method_signature(sig),
            };
            if !complete {
                return;
            }
        }
        let Some(body) = function.body(self.db) else {
            return;
        };
        let mut type_vars = inherited_type_vars.to_vec();
        type_vars.extend(sig_type_vars(function.def_id_value(self.db), sig));
        let lowerer = TypeLowering::from_item_resolutions(
            self.db,
            &self.item_resolutions,
            BinderEnv::from_type_vars(&type_vars),
        );
        let mut lowered = lowerer.lower_function(function);
        self.extend_lowering_diagnostics(&lowerer);
        let mut normalizer = AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
        lowered.scheme = normalizer.normalize_scheme(lowered.scheme);
        lowered.params = lowered
            .params
            .into_iter()
            .map(|param| normalizer.normalize_ty(param))
            .collect();
        lowered.ret = normalizer.normalize_ty(lowered.ret);
        self.diagnostics.extend(
            normalizer
                .take_errors()
                .into_iter()
                .map(alias_error_to_diagnostic)
                .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
        );
        let context = hir_nameres::BodyResolutionContext {
            module: self.hir_module,
            enclosing_contract,
            params: param_bindings(sig.params.atom()),
            type_vars: type_vars.clone(),
        };
        let body_map = hir_nameres::resolve_body_with_imports_and_policy(
            self.db,
            body,
            &context,
            &self.env,
            hir_nameres::NameresDiagnosticPolicy::Emit,
        );
        if !body_map.diagnostics.is_empty() {
            return;
        }
        let pre_typeck_desugar = crate::pre_typeck_desugar_body_tree(self.db, body);
        let body_arity_diagnostics = body_type_constructor_arity_diagnostics(
            self.db,
            self.module,
            body,
            &body_map,
            &pre_typeck_desugar,
        );
        if !body_arity_diagnostics.is_empty() {
            self.diagnostics.extend(
                body_arity_diagnostics
                    .into_iter()
                    .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
            );
            return;
        }
        let staged_params = lowered
            .params
            .iter()
            .map(|param| {
                if matches!(param.kind(self.db), TyKind::Comptime(_)) {
                    Some(ComptimeBindingOrigin::Declared)
                } else if ty_requires_comptime(self.db, *param) {
                    Some(ComptimeBindingOrigin::ComptimeOnlyType)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        // The comptime check reads the inferred types of the body's bindings:
        // inference runs first, its diagnostics are reported after the
        // check's, as before.
        let mut givens = lowered.scheme.body(self.db).preds(self.db).clone();
        givens.extend(extra_givens.iter().copied());
        let trait_env = trait_env_with_givens(self.db, self.trait_env, givens);
        let ctx = BodyTyContext::new(
            self.hir_module,
            body_map.clone(),
            type_vars.clone(),
            lowered.params,
            Some(lowered.ret),
        )
        .with_param_names(param_names(self.db, sig.params.atom()))
        .with_ret_display(
            sig.ret
                .map(|ret| crate::display::display_type_ref_source(self.db, ret)),
        )
        .with_entry_module(self.module)
        .with_trait_env(trait_env)
        .with_partial_data(partial_data_entries(&self.env))
        .with_pre_typeck_desugar(pre_typeck_desugar.clone());
        let result = infer_body(self.db, body, ctx);
        if let Some(root_sig) = callable_sig_from_semantic_scheme(self.db, sig, lowered.scheme) {
            let ComptimeCheckResult {
                diagnostics,
                obligations: _obligations,
            } = ComptimeChecker::new(
                self.db,
                ComptimeBodyContext {
                    entry_module: self.module,
                    hir_module: self.hir_module,
                    body_resolutions: body_map.clone(),
                    item_resolutions: self.item_resolutions.facts(),
                    type_vars: type_vars.clone(),
                    pre_typeck_desugar,
                    evaluability: self.evaluability.clone(),
                    binding_tys: Some(InferredBindingTys::from_result(&result)),
                },
                function,
                root_sig,
            )
            .check_function(function, body, &staged_params);
            self.diagnostics.extend(
                diagnostics
                    .into_iter()
                    .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
            );
        }
        self.latent_comptime_call_diagnostics(body, &body_map, &result);
        self.diagnostics.extend(
            result
                .diagnostics
                .iter()
                .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
        );
    }

    fn latent_comptime_call_diagnostics(
        &mut self,
        body: FuncBody<'db>,
        body_map: &hir_nameres::BodyResolutionMap<'db>,
        result: &InferenceResult<'db>,
    ) {
        for (call_expr, expr) in body.exprs(self.db).iter() {
            let ExprKind::Call { callee, args } = &expr.kind else {
                continue;
            };
            let Some(hir_nameres::Resolution::Def {
                def,
                kind: hir_nameres::DefResolutionKind::Function,
            }) = body_expr_resolution(body_map, body, *callee)
            else {
                continue;
            };
            let latent = self.latent_comptime_params(*def);
            if latent.is_empty() {
                continue;
            }
            for latent_param in latent {
                let Some(arg) = args.get(latent_param.index).copied() else {
                    continue;
                };
                let Some(arg_ty) = result.expr_ty(body, arg) else {
                    continue;
                };
                if !ty_is_closed_concrete(self.db, arg_ty)
                    || ty_requires_comptime(self.db, arg_ty)
                    || expr_is_literal_comptime(self.db, body, arg)
                {
                    continue;
                }
                self.diagnostics.push(AnyDiagnostic::Typeck(
                    TypeckDiagnostic::RuntimeToComptimeParam {
                        span: LabelSpan::from_span(
                            self.db,
                            body.exprs(self.db).get(arg).span(self.db),
                        ),
                        function: latent_param.function,
                        param: latent_param.param,
                    }
                    .lower(),
                ));
                let _ = call_expr;
            }
        }
    }

    fn latent_comptime_params(&self, def: DefId<'db>) -> Vec<LatentComptimeParam> {
        let Some(info) = self.function_lookup(def) else {
            return Vec::new();
        };
        let Some(body) = info.function.body(self.db) else {
            return Vec::new();
        };
        let Some(target_module) = module_for_def(self.db, self.module, def) else {
            return Vec::new();
        };
        let Some(module) = module_hir(self.db, target_module) else {
            return Vec::new();
        };
        let Some(item_resolutions) = item_resolution_facts_for_module(self.db, target_module)
        else {
            return Vec::new();
        };
        let Some(scheme) = function_scheme_for_entry(self.db, self.module, def) else {
            return Vec::new();
        };
        let Some(root_sig) =
            callable_sig_from_semantic_scheme(self.db, info.function.sig(self.db), scheme)
        else {
            return Vec::new();
        };
        let Some(body_map) =
            body_resolution_for_function_with_imports(self.db, module, &info, Some(&self.env))
        else {
            return Vec::new();
        };
        if !body_map.diagnostics.is_empty() {
            return Vec::new();
        }
        let pre_typeck_desugar = crate::pre_typeck_desugar_body_tree(self.db, body);
        let ComptimeCheckResult {
            diagnostics: _,
            obligations,
        } = ComptimeChecker::new(
            self.db,
            ComptimeBodyContext {
                entry_module: self.module,
                hir_module: module,
                body_resolutions: body_map,
                item_resolutions,
                type_vars: info.type_vars.clone(),
                pre_typeck_desugar,
                evaluability: self.evaluability.clone(),
                binding_tys: None,
            },
            info.function,
            root_sig,
        )
        // Only the obligations are read here: no assignment is reported.
        .check_function(info.function, body, &[]);
        let param_names = param_names(self.db, info.function.sig(self.db).params.atom());
        let mut out = Vec::new();
        for obligation in obligations {
            let ComptimeObligationKind::CallParam {
                function, param, ..
            } = obligation.kind
            else {
                continue;
            };
            let ExprKind::Ident(name) = &body.exprs(self.db).get(obligation.expr).kind else {
                continue;
            };
            let name = (*name.atom()).text(self.db);
            let Some(index) = param_names.iter().position(|param| param == name) else {
                continue;
            };
            out.push(LatentComptimeParam {
                index,
                function,
                param,
            });
        }
        out.sort_by_key(|param| param.index);
        out.dedup();
        out
    }

    fn function_lookup(&self, def: DefId<'db>) -> Option<FunctionLookup<'db>> {
        let module = module_for_def(self.db, self.module, def)
            .and_then(|module| module_hir(self.db, module))
            .unwrap_or(self.hir_module);
        find_function_info(self.db, module, def)
    }

    fn contract_field_declarations(
        &mut self,
        contract: ContractDef<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        for field in contract.fields(self.db) {
            let field_lowerer = TypeLowering::from_item_resolutions(
                self.db,
                &self.item_resolutions,
                BinderEnv::from_type_vars(inherited_type_vars),
            );
            let field_ty = field_lowerer.lower_field(field).ty;
            self.extend_lowering_diagnostics(&field_lowerer);
            let mut normalizer =
                AliasNormalizer::new(self.db, self.hir_module, &self.item_resolutions);
            let field_ty = normalizer.normalize_ty(field_ty);
            self.diagnostics.extend(
                normalizer
                    .take_errors()
                    .into_iter()
                    .map(alias_error_to_diagnostic)
                    .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
            );

            self.contract_field_storage_obligation(field, field_ty, inherited_type_vars);
        }
    }

    fn contract_field_storage_obligation(
        &mut self,
        field: &FieldDef<'db>,
        field_ty: Ty<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
    ) {
        if ty_contains_error(field_ty, self.db) {
            return;
        }
        let imports = self.env.import_surface();
        let Some(pred) =
            crate::solver::contract_field_storage_predicate(self.db, &imports, field_ty)
        else {
            return;
        };
        let report = solve_report(
            self.db,
            self.trait_env,
            canonical_goal_with_allowed(self.db, pred, Vec::new()),
        );
        if let Solution::Unique { evidence, .. } = &report.solution {
            if let Some(crate::solver::DerivedStorageImplementationFailure {
                pred: implementation_pred,
                report: implementation_report,
            }) = crate::solver::derived_storage_implementation_failure(
                self.db,
                evidence,
                crate::solver::StorageAccess::Read,
            ) {
                self.push_contract_field_constraint_diagnostic(
                    field,
                    implementation_pred,
                    inherited_type_vars,
                    implementation_report,
                );
                return;
            }
            self.push_contract_field_constraint_diagnostic(
                field,
                pred,
                inherited_type_vars,
                Some(report),
            );
            return;
        }
        self.push_contract_field_constraint_diagnostic(
            field,
            pred,
            inherited_type_vars,
            Some(report),
        );
    }

    fn push_contract_field_constraint_diagnostic(
        &mut self,
        field: &FieldDef<'db>,
        pred: Pred<'db>,
        inherited_type_vars: &[hir_nameres::TypeVarBinding<'db>],
        report: Option<crate::solver::SolverReport<'db>>,
    ) {
        if matches!(
            report.as_ref(),
            Some(crate::solver::SolverReport {
                solution: Solution::Unique { .. },
                exhausted: false,
                ..
            })
        ) {
            return;
        }
        let span = LabelSpan::from_span(self.db, field.ty().span(self.db));
        let type_var_names = inherited_type_vars
            .iter()
            .map(|var| (*var.name.atom()).text(self.db).to_owned())
            .collect::<Vec<_>>();
        let pred = crate::display::display_pred_source(self.db, pred, &type_var_names);
        let diagnostic = match report {
            None => TypeckDiagnostic::UnsatisfiedConstraint { span, pred },
            Some(report) if report.exhausted => {
                TypeckDiagnostic::SolverFuelExhausted { span, pred }
            }
            Some(report) => match report.solution {
                Solution::Unique { .. } => return,
                Solution::Ambiguous { candidates } => TypeckDiagnostic::AmbiguousConstraint {
                    span,
                    pred,
                    candidates: vec![format!("{} matching candidates", candidates.len())],
                },
                Solution::NoSolution => TypeckDiagnostic::UnsatisfiedConstraint { span, pred },
            },
        };
        self.diagnostics
            .push(AnyDiagnostic::Typeck(diagnostic.lower()));
    }

    fn extend_lowering_diagnostics(&mut self, lowerer: &TypeLowering<'db>) {
        self.diagnostics.extend(
            lowerer
                .take_diagnostics()
                .into_iter()
                .map(lowering_diagnostic_to_typeck)
                .map(|diagnostic| AnyDiagnostic::Typeck(diagnostic.lower())),
        );
    }

    fn require_complete_signature(&mut self, sig: &FuncSig<'db>) -> bool {
        if is_complete_signature(sig) {
            return true;
        }
        self.diagnostics.push(AnyDiagnostic::Typeck(
            TypeckDiagnostic::IncompleteSignature {
                span: LabelSpan::from_span(self.db, sig.name.span(self.db)),
                signature: format_func_sig(self.db, sig),
            }
            .lower(),
        ));
        false
    }

    fn require_complete_method_signature(&mut self, sig: &FuncSig<'db>) -> bool {
        if is_complete_signature(sig) {
            return true;
        }
        self.diagnostics.push(AnyDiagnostic::Typeck(
            TypeckDiagnostic::IncompleteMethodSignature {
                span: LabelSpan::from_span(self.db, sig.name.span(self.db)),
                signature: format_func_sig(self.db, sig),
            }
            .lower(),
        ));
        false
    }
}

fn ty_contains_error<'db>(ty: Ty<'db>, db: &'db dyn Db) -> bool {
    match ty.kind(db) {
        TyKind::Error => true,
        TyKind::Named { args, .. } | TyKind::Tuple(args) => {
            args.iter().any(|arg| ty_contains_error(*arg, db))
        }
        TyKind::Function { params, ret } => {
            params.iter().any(|param| ty_contains_error(*param, db)) || ty_contains_error(*ret, db)
        }
        TyKind::Comptime(inner) => ty_contains_error(*inner, db),
        TyKind::Unknown | TyKind::BoundVar(_) => false,
    }
}
