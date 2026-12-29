use super::*;

mod assembly;

pub(super) struct BodyResolver<'db, 'a> {
    db: &'db dyn Db,
    scope: &'a ItemScopeFacts<'db>,
    imports: &'a dyn ImportedNames<'db>,
    contract: Option<DefId<'db>>,
    local_scopes: Vec<FxHashMap<String, (Resolution<'db>, Span<'db>)>>,
    scope_spans: Vec<Span<'db>>,
    type_vars: Vec<TypeVarBinding<'db>>,
    pub(super) map: BodyResolutionMap<'db>,
}

impl<'db, 'a> BodyResolver<'db, 'a> {
    pub(super) fn new(
        db: &'db dyn Db,
        scope: &'a ItemScopeFacts<'db>,
        imports: &'a dyn ImportedNames<'db>,
        contract: Option<DefId<'db>>,
    ) -> Self {
        Self {
            db,
            scope,
            imports,
            contract,
            local_scopes: Vec::new(),
            scope_spans: Vec::new(),
            type_vars: Vec::new(),
            map: BodyResolutionMap::default(),
        }
    }

    pub(super) fn body(&mut self, body: FuncBody<'db>) {
        for stmt in body.top_level_stmts(self.db) {
            self.stmt(body, *stmt);
        }
    }

    pub(super) fn stmt(&mut self, body: FuncBody<'db>, stmt_id: Id<Stmt<'db>>) {
        let stmt = body.stmts(self.db).get(stmt_id);
        match &stmt.kind {
            StmtKind::Let { name, ty, init, .. } => {
                if let Some(ty) = ty {
                    self.ty(*ty);
                }
                if let Some(init) = init {
                    // A let initializer is evaluated in
                    // the pre-binder scope, so the new local is inserted after
                    // the initializer has been resolved.
                    self.expr(body, *init);
                }
                let resolution = Resolution::Local(LocalBinding::Let {
                    body,
                    stmt: stmt_id,
                });
                self.add_local(name, resolution.clone(), stmt.span);
                self.map.record_stmt(body, stmt_id, resolution);
            }
            StmtKind::Return(expr) => {
                if let Some(expr) = expr {
                    self.expr(body, *expr);
                }
            }
            StmtKind::Expr(expr) => self.expr(body, *expr),
            StmtKind::Assign { lhs, rhs, .. } => {
                if let ExprKind::Ident(name) = &body.exprs(self.db).get(*lhs).kind {
                    // A compound assignment reads the name first, so it
                    // cannot become a declaration.
                    let hint = (!self.is_compound_assignment(body, name, *rhs))
                        .then_some(UndefinedNameHint::AssignmentTarget);
                    let resolution = self.resolve_ident_with_hint(name, hint);
                    self.map.record_expr(body, *lhs, resolution);
                } else {
                    self.expr(body, *lhs);
                }
                self.expr(body, *rhs);
            }
            StmtKind::Match { scrutinees, arms } => {
                for scrutinee in scrutinees {
                    self.expr(body, *scrutinee);
                }
                for arm in arms {
                    self.match_arm(body, arm);
                }
            }
            StmtKind::For {
                init,
                cond,
                post,
                body: for_body,
            } => {
                // Lexical scopes are explicit Block nodes: one encloses the
                // loop and its initializer, with nested body/post blocks.
                for stmt in init {
                    self.stmt(body, *stmt);
                }
                self.expr(body, *cond);
                for stmt in post {
                    self.stmt(body, *stmt);
                }
                for stmt in for_body {
                    self.stmt(body, *stmt);
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(body, *cond);
                for stmt in then_body {
                    self.stmt(body, *stmt);
                }
                if let Some(else_body) = else_body {
                    for stmt in else_body {
                        self.stmt(body, *stmt);
                    }
                }
            }
            StmtKind::Block { body: block } => {
                self.with_scope(stmt.span, |resolver| {
                    for stmt in block {
                        resolver.stmt(body, *stmt);
                    }
                });
            }
            StmtKind::Assembly { body } => self.assembly(body),
            StmtKind::Break | StmtKind::Continue | StmtKind::Error => {}
        }
    }

    fn match_arm(&mut self, body: FuncBody<'db>, arm: &MatchArm<'db>) {
        self.with_scope(arm.span, |resolver| {
            let mut first_bindings = FxHashMap::default();
            for pat in &arm.pats {
                resolver.pat(body, *pat, &mut first_bindings);
            }
            if let Some(guard) = arm.guard {
                resolver.expr(body, guard);
            }
            for stmt in &arm.body {
                resolver.stmt(body, *stmt);
            }
        });
    }

    fn expr(&mut self, body: FuncBody<'db>, expr_id: Id<Expr<'db>>) {
        let expr = body.exprs(self.db).get(expr_id);
        match &expr.kind {
            ExprKind::Lit(_) => {}
            ExprKind::Error => {
                self.map.record_expr(body, expr_id, Resolution::Err);
            }
            ExprKind::Ident(name) => {
                let resolution = self.resolve_ident(name);
                self.map.record_expr(body, expr_id, resolution);
            }
            ExprKind::DotCtor { name, args, .. } => {
                for arg in args {
                    self.expr(body, *arg);
                }
                let leaf = ident_text_str(self.db, name);
                let resolution = if self.has_constructor_leaf(leaf) {
                    Resolution::DotCtorDeferred
                } else if self.imports.may_contain_unknown_unqualified(
                    self.db,
                    Namespace::Term,
                    leaf,
                ) {
                    Resolution::Err
                } else {
                    self.map.diagnostics.push(self.undefined_name_diag(
                        leaf,
                        name.span(self.db),
                        UndefinedNameKind::Other,
                    ));
                    Resolution::Err
                };
                self.map.record_expr(body, expr_id, resolution);
            }
            ExprKind::NewArray { ty, len, .. } => {
                self.ty(*ty);
                self.expr(body, *len);
            }
            ExprKind::Proxy { ty, .. } => {
                self.ty(*ty);
                if let Some(resolution) = self.lookup_type("Proxy") {
                    self.map.record_expr(body, expr_id, resolution);
                }
            }
            ExprKind::Lambda {
                params,
                ret,
                body: lambda_body,
            } => {
                diagnostic::check_list_names(
                    self.db,
                    params.atom().iter().filter_map(param_name),
                    "parameter list",
                    &mut self.map.diagnostics,
                );
                for param in params.atom() {
                    self.param_type(param);
                }
                if let Some(ret) = ret {
                    self.ty(*ret);
                }
                self.with_scope(lambda_body.span(self.db), |resolver| {
                    for (index, param) in params.atom().iter().enumerate() {
                        if let Some(name) = param_name(param) {
                            resolver.add_param(*lambda_body, index, name);
                        }
                    }
                    resolver.body(*lambda_body);
                });
            }
            ExprKind::BinOp { lhs, rhs, .. } => {
                self.expr(body, *lhs);
                self.expr(body, *rhs);
            }
            ExprKind::Index { base, index } => {
                self.expr(body, *base);
                self.expr(body, *index);
            }
            ExprKind::Slice { base, start, end } => {
                self.expr(body, *base);
                for bound in start.iter().chain(end) {
                    self.expr(body, *bound);
                }
            }
            ExprKind::Call { callee, args } => {
                self.call_callee(body, *callee);
                for arg in args {
                    self.expr(body, *arg);
                }
            }
            ExprKind::Field { base, field } => {
                if self.is_namespace_qualifier(body, *base) {
                    let access_path =
                        expr_path(self.db, body, expr_id).map(|segments| segments.join("."));
                    self.expr_as_qualifier(body, *base, access_path.as_deref());
                } else {
                    self.expr(body, *base);
                }
                if let Some(resolution) = self.resolve_field_expr(body, *base, field) {
                    self.map.record_expr(body, expr_id, resolution);
                }
            }
            ExprKind::TypeAnnot { expr, ty } => {
                self.expr(body, *expr);
                self.ty(*ty);
            }
            ExprKind::UnaryOp { expr, .. } => self.expr(body, *expr),
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr(body, *cond);
                self.expr(body, *then_expr);
                self.expr(body, *else_expr);
            }
            ExprKind::Tuple(elems) | ExprKind::Array(elems) => {
                for elem in elems {
                    self.expr(body, *elem);
                }
            }
        }
    }

    fn pat(
        &mut self,
        body: FuncBody<'db>,
        pat_id: Id<Pat<'db>>,
        first_bindings: &mut FxHashMap<Ident<'db>, Span<'db>>,
    ) {
        let pat = body.pats(self.db).get(pat_id);
        match &pat.kind {
            PatKind::Wildcard | PatKind::Lit(_) => {}
            PatKind::Error => {
                self.map.record_pat(body, pat_id, Resolution::Err);
            }
            PatKind::Var(name) => {
                let leaf = ident_text_str(self.db, name);
                let resolution = if let Some(
                    res @ Resolution::Builtin(BuiltinKind::Constructor(
                        BuiltinCtor::True | BuiltinCtor::False,
                    )),
                ) = builtin_term(leaf)
                {
                    res
                } else if let Some(res) = self.same_name_constructor_resolution(leaf) {
                    // A constructor sharing its type's name may be referenced
                    // without a qualifier.
                    res
                } else if self.has_user_constructor_leaf(leaf) {
                    // Any other in-scope constructor must be written qualified;
                    // silently binding it as a variable would turn the arm into
                    // a catch-all.
                    self.map.diagnostics.push(unqualified_constructor(
                        self.db,
                        leaf,
                        name.span(self.db),
                        self.constructor_qualification(leaf),
                    ));
                    Resolution::Err
                } else {
                    self.bind_pattern_name(body, pat_id, name, first_bindings)
                };
                self.map.record_pat(body, pat_id, resolution);
            }
            PatKind::Ctor { head, args } => {
                for arg in args {
                    self.pat(body, *arg, first_bindings);
                }
                let resolution = match head {
                    PatCtorHead::Deferred { .. } => Resolution::DotCtorDeferred,
                    PatCtorHead::Qualified { qualifier, name } => {
                        let qualifier_text = ident_text_str(self.db, qualifier);
                        let qualified = qualify(qualifier_text, ident_text_str(self.db, name));
                        self.lookup_ctor(&qualified).unwrap_or_else(|| {
                            if self
                                .imports
                                .has_incomplete_module_qualifier(self.db, qualifier_text)
                            {
                                return Resolution::Err;
                            }
                            if let Some(diagnostic) = self.hidden_constructor_diag(
                                qualifier_text,
                                ident_text_str(self.db, name),
                                name.span(self.db),
                            ) {
                                self.map.diagnostics.push(diagnostic);
                                return Resolution::Err;
                            }
                            let kind = if self.lookup_type(qualifier_text).is_some()
                                || self.lookup_module(qualifier_text).is_some()
                            {
                                UndefinedNameKind::Field
                            } else {
                                UndefinedNameKind::QualifiedConstructor {
                                    access_path: qualified.clone(),
                                }
                            };
                            self.map.diagnostics.push(self.undefined_name_diag(
                                &qualified,
                                name.span(self.db),
                                kind,
                            ));
                            Resolution::Err
                        })
                    }
                    PatCtorHead::Unqualified { name } => {
                        let leaf = ident_text_str(self.db, name);
                        if self.imports.may_contain_unknown_unqualified(
                            self.db,
                            Namespace::Term,
                            leaf,
                        ) {
                            Resolution::Err
                        } else if self.has_constructor_leaf(leaf) {
                            self.same_name_constructor_resolution(leaf)
                                .unwrap_or_else(|| {
                                    if matches!(
                                        builtin_term(leaf),
                                        Some(Resolution::Builtin(BuiltinKind::Constructor(_)))
                                    ) {
                                        // Primitive constructors (`pair`, `inl`, ...) stay
                                        // legal unqualified; their concrete constructor is
                                        // picked from the expected type during inference.
                                        Resolution::DotCtorDeferred
                                    } else {
                                        self.map.diagnostics.push(unqualified_constructor(
                                            self.db,
                                            leaf,
                                            name.span(self.db),
                                            self.constructor_qualification(leaf),
                                        ));
                                        Resolution::Err
                                    }
                                })
                        } else if args.is_empty() {
                            self.bind_pattern_name(body, pat_id, name, first_bindings)
                        } else if let Some(diagnostic) =
                            self.hidden_pattern_constructor_diag(leaf, name.span(self.db))
                        {
                            self.map.diagnostics.push(diagnostic);
                            Resolution::Err
                        } else {
                            self.map
                                .diagnostics
                                .push(invalid_pattern(self.db, pat.span));
                            Resolution::Err
                        }
                    }
                };
                self.map.record_pat(body, pat_id, resolution);
            }
            PatKind::ComptimeLabel { expr, .. } => self.expr(body, *expr),
            PatKind::Tuple { elems } => {
                for elem in elems {
                    self.pat(body, *elem, first_bindings);
                }
            }
        }
    }

    fn bind_pattern_name(
        &mut self,
        body: FuncBody<'db>,
        pat: Id<Pat<'db>>,
        name: &SpannedElem<'db, Ident<'db>>,
        first_bindings: &mut FxHashMap<Ident<'db>, Span<'db>>,
    ) -> Resolution<'db> {
        let ident = *name.atom();
        let span = name.span(self.db);
        let text = ident.text(self.db);
        match first_bindings.entry(ident) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(span);
            }
            std::collections::hash_map::Entry::Occupied(entry) => {
                self.map
                    .diagnostics
                    .push(NameresDiagnostic::DuplicatePatternBinding {
                        name: text.to_owned(),
                        span: LabelSpan::from_span(self.db, span),
                        first: LabelSpan::from_span(self.db, *entry.get()),
                    });
            }
        }
        let resolution = Resolution::Local(LocalBinding::Pattern { body, pat });
        self.add_local(name, resolution.clone(), span);
        resolution
    }

    fn ty(&mut self, ty: TypeRef<'db>) {
        match ty.kind(self.db) {
            TypeRefKind::Named {
                qualifier,
                name,
                args,
            } => {
                for arg in args.atom() {
                    self.ty(*arg);
                }
                let resolution = if let Some(qualifier) = qualifier {
                    let qualifier_text = ident_text_str(self.db, qualifier);
                    let qualified = qualify(qualifier_text, ident_text_str(self.db, name));
                    self.lookup_type_entry(&qualified).unwrap_or_else(|| {
                        if self
                            .imports
                            .has_incomplete_module_qualifier(self.db, qualifier_text)
                        {
                            return Resolution::Err;
                        }
                        self.map
                            .diagnostics
                            .push(self.undefined_type_ctor_diag(&qualified, name.span(self.db)));
                        Resolution::Err
                    })
                } else {
                    let name_text = ident_text_str(self.db, name);
                    self.lookup_type_entry(name_text).unwrap_or_else(|| {
                        self.map
                            .diagnostics
                            .push(self.undefined_type_ctor_diag(name_text, name.span(self.db)));
                        Resolution::Err
                    })
                };
                let resolution = in_type_position(self.db, resolution);
                self.map.types.push(TypeResolution { ty, resolution });
            }
            TypeRefKind::Fn { params, ret } => {
                for param in params.atom() {
                    self.ty(*param);
                }
                self.ty(*ret);
            }
            TypeRefKind::Comptime { inner, .. } | TypeRefKind::Array { elem: inner, .. } => {
                self.ty(*inner)
            }
            TypeRefKind::Tuple { elems } => {
                for elem in elems.atom() {
                    self.ty(*elem);
                }
            }
            TypeRefKind::Resolved { .. } => {}
            TypeRefKind::Error { .. } => {
                self.map.types.push(TypeResolution {
                    ty,
                    resolution: Resolution::Err,
                });
            }
        }
    }

    fn param_type(&mut self, param: &FuncParam<'db>) {
        if let FuncParam::Typed { ty, .. } = param {
            self.ty(*ty);
        }
    }

    /// Whether `rhs` is what the parser builds for a compound assignment such
    /// as `target += 1`: an operator expression whose operand is a copy of
    /// `target`, at the same span.
    fn is_compound_assignment(
        &self,
        body: FuncBody<'db>,
        target: &SpannedElem<'db, Ident<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> bool {
        let exprs = body.exprs(self.db);
        let operand = match &exprs.get(rhs).kind {
            ExprKind::BinOp { lhs, .. } => *lhs,
            ExprKind::UnaryOp { expr, .. } => *expr,
            _ => return false,
        };
        matches!(
            &exprs.get(operand).kind,
            ExprKind::Ident(read) if read.span(self.db) == target.span(self.db)
        )
    }

    fn resolve_ident(&mut self, name: &SpannedElem<'db, Ident<'db>>) -> Resolution<'db> {
        self.resolve_ident_with_hint(name, None)
    }

    fn resolve_ident_with_hint(
        &mut self,
        name: &SpannedElem<'db, Ident<'db>>,
        hint: Option<UndefinedNameHint>,
    ) -> Resolution<'db> {
        let text = ident_text_str(self.db, name);
        self.lookup_local(text)
            // Contract fields intentionally beat same-name functions in the
            // contract term surface.
            .or_else(|| self.lookup_field(text))
            .or_else(|| self.lookup_qualified_term(text))
            .or_else(|| self.lookup_unqualified_class_method(text))
            .or_else(|| self.same_name_constructor_resolution(text))
            .or_else(|| self.lookup_type(text))
            .or_else(|| self.lookup_module(text))
            .unwrap_or_else(|| {
                if self
                    .imports
                    .may_contain_unknown_unqualified(self.db, Namespace::Term, text)
                {
                    return Resolution::Err;
                }
                if self.has_user_constructor_leaf(text) {
                    // The name is visible only as a constructor of some type;
                    // referencing it without its type qualifier is an error.
                    self.map.diagnostics.push(unqualified_constructor(
                        self.db,
                        text,
                        name.span(self.db),
                        self.constructor_qualification(text),
                    ));
                    return Resolution::Err;
                }
                self.map
                    .diagnostics
                    .push(self.undefined_name_diag_with_hint(
                        text,
                        name.span(self.db),
                        UndefinedNameKind::Term,
                        None,
                        hint,
                    ));
                Resolution::Err
            })
    }

    fn call_callee(&mut self, body: FuncBody<'db>, expr_id: Id<Expr<'db>>) {
        let expr = body.exprs(self.db).get(expr_id);
        match &expr.kind {
            ExprKind::Ident(name) => {
                let resolution = self.resolve_call_ident(name);
                self.map.record_expr(body, expr_id, resolution);
            }
            ExprKind::Field { base, field } => {
                self.call_field_callee(body, expr_id, *base, field);
            }
            _ => self.expr(body, expr_id),
        }
    }

    fn call_field_callee(
        &mut self,
        body: FuncBody<'db>,
        expr_id: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        field: &SpannedElem<'db, Ident<'db>>,
    ) {
        if self.is_namespace_qualifier(body, base) {
            self.expr(body, expr_id);
            return;
        }

        // An unshadowed class/module/type path keeps priority over UFCS.
        // A local receiver remains a value even when its name also denotes
        // an imported module or a type.
        if let Some(resolution) = self.resolve_field_expr(body, base, field) {
            let access_path = expr_path(self.db, body, expr_id).map(|segments| segments.join("."));
            self.expr_as_qualifier(body, base, access_path.as_deref());
            self.map.record_expr(body, expr_id, resolution);
            return;
        }

        // A named receiver must denote a value; any other receiver expression
        // (`xs[i].push(v)`, `make().length()`) is a value already.
        let base_is_value = match &body.exprs(self.db).get(base).kind {
            ExprKind::Ident(name) => {
                let resolution = self.resolve_ident(name);
                self.map.record_expr(body, base, resolution.clone());
                matches!(
                    resolution,
                    Resolution::Field(_)
                        | Resolution::Local(
                            LocalBinding::Let { .. } | LocalBinding::Pattern { .. }
                        )
                        | Resolution::Param(_)
                )
            }
            _ => {
                self.expr(body, base);
                true
            }
        };

        if !base_is_value {
            return;
        }

        let method = ident_text_str(self.db, field);
        let resolution = self
            .lookup_unique_visible_class_method(method)
            .or_else(|| self.interface_method_deferred(method))
            .unwrap_or_else(|| {
                let function = match self.lookup_qualified_term(method) {
                    Some(Resolution::Def {
                        def,
                        kind: DefResolutionKind::Function,
                    }) => Some(def),
                    _ => None,
                };
                let hint = function.map(|function| UndefinedNameHint::FunctionCalledAsMethod {
                    receiver: expr_path(self.db, body, base).map(|segments| segments.join(".")),
                    has_parameters: self.imports.function_parameter_count(self.db, function)
                        != Some(0),
                });
                self.map
                    .diagnostics
                    .push(self.undefined_name_diag_with_hint(
                        method,
                        field.span(self.db),
                        UndefinedNameKind::Field,
                        None,
                        hint,
                    ));
                Resolution::Err
            });
        self.map.record_expr(body, expr_id, resolution);
    }

    fn resolve_call_ident(&mut self, name: &SpannedElem<'db, Ident<'db>>) -> Resolution<'db> {
        let text = ident_text_str(self.db, name);
        self.lookup_local(text)
            .or_else(|| self.lookup_qualified_term(text))
            .or_else(|| self.lookup_field(text))
            .or_else(|| self.lookup_unqualified_class_method(text))
            .or_else(|| self.same_name_constructor_resolution(text))
            .unwrap_or_else(|| self.resolve_ident(name))
    }

    fn expr_as_qualifier(
        &mut self,
        body: FuncBody<'db>,
        expr_id: Id<Expr<'db>>,
        access_path: Option<&str>,
    ) {
        let expr = body.exprs(self.db).get(expr_id);
        match &expr.kind {
            ExprKind::Ident(name) => {
                let text = ident_text_str(self.db, name);
                let resolution = self
                    .lookup_type(text)
                    .or_else(|| self.lookup_module(text))
                    .or_else(|| self.lookup_qualified_term(text))
                    .unwrap_or_else(|| {
                        if self.imports.may_contain_unknown_unqualified(
                            self.db,
                            Namespace::Module,
                            text,
                        ) {
                            return Resolution::Err;
                        }
                        self.map.diagnostics.push(self.undefined_name_diag(
                            text,
                            name.span(self.db),
                            UndefinedNameKind::ModuleQualifier {
                                access_path: access_path.unwrap_or(text).to_owned(),
                            },
                        ));
                        Resolution::Err
                    });
                self.map.record_expr(body, expr_id, resolution);
            }
            ExprKind::Field { base, field } => {
                self.expr_as_qualifier(body, *base, access_path);
                if let Some(resolution) = self.resolve_field_expr(body, *base, field) {
                    self.map.record_expr(body, expr_id, resolution);
                }
            }
            _ => self.expr(body, expr_id),
        }
    }

    fn resolve_field_expr(
        &mut self,
        body: FuncBody<'db>,
        base: Id<Expr<'db>>,
        field: &SpannedElem<'db, Ident<'db>>,
    ) -> Option<Resolution<'db>> {
        let path = expr_path(self.db, body, base)?;
        if path
            .first()
            .is_some_and(|first| self.lookup_local(first).is_some())
        {
            return None;
        }
        let qualifier = path.join(".");
        let field_text = ident_text_str(self.db, field);
        let qualified = qualify(&qualifier, field_text);

        if let Some(resolution) = self.lookup_qualified_term(&qualified) {
            return Some(resolution);
        }

        if let Some(resolution) = self.lookup_type(&qualified) {
            return Some(resolution);
        }

        if matches!(
            self.lookup_type(&qualifier),
            Some(
                Resolution::Def {
                    kind: DefResolutionKind::Adt
                        | DefResolutionKind::Contract
                        | DefResolutionKind::Class
                        | DefResolutionKind::Interface
                        | DefResolutionKind::TypeAlias,
                    ..
                } | Resolution::Builtin(BuiltinKind::Type(_) | BuiltinKind::Class(_))
            )
        ) {
            let diagnostic = self
                .hidden_constructor_diag(&qualifier, field_text, field.span(self.db))
                .unwrap_or_else(|| {
                    self.undefined_name_diag(
                        field_text,
                        field.span(self.db),
                        UndefinedNameKind::Field,
                    )
                });
            self.map.diagnostics.push(diagnostic);
            return Some(Resolution::Err);
        }

        if self.lookup_module(&qualifier).is_some() {
            if self.lookup_module(&qualified).is_none() {
                if self
                    .imports
                    .has_incomplete_module_qualifier(self.db, &qualifier)
                {
                    return Some(Resolution::Err);
                }
                let private_candidate = self.imports.private_candidate(
                    self.db,
                    Namespace::Term,
                    &qualifier,
                    field_text,
                );
                self.map
                    .diagnostics
                    .push(self.undefined_name_diag_with_private(
                        field_text,
                        field.span(self.db),
                        UndefinedNameKind::ModuleMember {
                            access_path: qualified,
                        },
                        private_candidate,
                    ));
                return Some(Resolution::Err);
            }
            return Some(Resolution::Module(ModuleRef {
                owner: self.scope.module.def_id_value(self.db),
                name: qualified,
            }));
        }

        None
    }

    fn undefined_name_diag(
        &self,
        name: &str,
        span: Span<'db>,
        kind: UndefinedNameKind,
    ) -> NameresDiagnostic {
        self.undefined_name_diag_with_private(name, span, kind, None)
    }

    fn undefined_name_diag_with_private(
        &self,
        name: &str,
        span: Span<'db>,
        kind: UndefinedNameKind,
        private_candidate: Option<PrivateCandidate>,
    ) -> NameresDiagnostic {
        self.undefined_name_diag_with_hint(name, span, kind, private_candidate, None)
    }

    fn undefined_name_diag_with_hint(
        &self,
        name: &str,
        span: Span<'db>,
        kind: UndefinedNameKind,
        private_candidate: Option<PrivateCandidate>,
        hint: Option<UndefinedNameHint>,
    ) -> NameresDiagnostic {
        let suggest = private_candidate.is_none()
            && !matches!(hint, Some(UndefinedNameHint::FunctionCalledAsMethod { .. }));
        let suggestion = suggest
            .then(|| best_name_suggestion(name, self.name_candidate_names()))
            .flatten();
        undefined_name(
            self.db,
            name,
            span,
            kind,
            suggestion,
            private_candidate,
            hint,
        )
    }

    /// Returns an `SC0122` diagnostic when `qualifier` names an imported data
    /// type whose constructor `name` the module it was imported from does not
    /// export.
    fn hidden_constructor_diag(
        &self,
        qualifier: &str,
        name: &str,
        span: Span<'db>,
    ) -> Option<NameresDiagnostic> {
        let Some(Resolution::Def {
            def,
            kind: DefResolutionKind::Adt,
        }) = self.lookup_type(qualifier)
        else {
            return None;
        };
        let constructor = self.imports.hidden_constructor(self.db, def, name)?;
        Some(NameresDiagnostic::HiddenConstructor {
            span: LabelSpan::from_span(self.db, span),
            constructor,
        })
    }

    /// Returns an `SC0122` diagnostic when the unqualified pattern head `name`
    /// refers to a hidden constructor: the one named like the imported data
    /// type `name`, or the only hidden constructor called `name`.
    fn hidden_pattern_constructor_diag(
        &self,
        name: &str,
        span: Span<'db>,
    ) -> Option<NameresDiagnostic> {
        let same_name = match self.lookup_type(name) {
            Some(Resolution::Def {
                def,
                kind: DefResolutionKind::Adt,
            }) => self.imports.hidden_same_name_constructor(self.db, def),
            _ => None,
        };
        let constructor =
            same_name.or_else(|| self.imports.hidden_constructor_named(self.db, name))?;
        Some(NameresDiagnostic::HiddenConstructor {
            span: LabelSpan::from_span(self.db, span),
            constructor,
        })
    }

    fn undefined_type_ctor_diag(&self, name: &str, span: Span<'db>) -> NameresDiagnostic {
        let constructor_candidate = unique_constructor_type_candidate(
            self.constructor_type_candidates(name)
                .into_iter()
                .filter(|candidate| candidate.ctor_name == name),
        );
        let suggestion = constructor_candidate
            .is_none()
            .then(|| best_name_suggestion(name, self.type_candidate_names()))
            .flatten();
        undefined_type_ctor(self.db, name, span, suggestion, constructor_candidate)
    }

    fn constructor_qualification(&self, leaf: &str) -> Option<String> {
        unique_constructor_type_candidate(
            self.constructor_type_candidates(leaf)
                .into_iter()
                .filter(|candidate| candidate.ctor_name == leaf),
        )
        .map(|candidate| qualify(&candidate.ty_name, &candidate.ctor_name))
    }

    fn name_candidate_names(&self) -> Vec<String> {
        let mut names = Vec::new();
        for scope in &self.local_scopes {
            names.extend(scope.keys().cloned());
        }
        if let Some(contract) = self
            .contract
            .and_then(|contract| self.scope.contract_scope(contract))
        {
            names.extend(contract.fields.iter().map(|entry| entry.name.clone()));
            names.extend(contract.terms.iter().map(|entry| entry.name.clone()));
            names.extend(contract.types.iter().map(|entry| entry.name.clone()));
        }
        names.extend(self.scope.terms.iter().map(|entry| entry.name.clone()));
        names.extend(self.scope.types.iter().map(|entry| entry.name.clone()));
        names.extend(self.scope.modules.iter().map(|entry| entry.name.clone()));
        names.extend(self.imports.candidate_names(self.db, Namespace::Term));
        names.extend(self.imports.candidate_names(self.db, Namespace::Type));
        names.extend(self.imports.candidate_names(self.db, Namespace::Module));
        names
    }

    fn type_candidate_names(&self) -> Vec<String> {
        let mut names = Vec::new();
        names.extend(
            self.type_vars
                .iter()
                .map(|var| ident_text_str(self.db, &var.name).to_owned()),
        );
        if let Some(contract) = self
            .contract
            .and_then(|contract| self.scope.contract_scope(contract))
        {
            names.extend(contract.types.iter().map(|entry| entry.name.clone()));
        }
        names.extend(self.scope.types.iter().map(|entry| entry.name.clone()));
        names.extend(self.imports.candidate_names(self.db, Namespace::Type));
        names
    }

    fn constructor_type_candidates(&self, leaf: &str) -> Vec<ConstructorTypeCandidate> {
        let mut candidates = Vec::new();
        if let Some(contract) = self
            .contract
            .and_then(|contract| self.scope.contract_scope(contract))
        {
            collect_constructor_type_candidates(
                self.db,
                &contract.ctor_lists,
                leaf,
                &mut candidates,
            );
        }
        collect_constructor_type_candidates(self.db, &self.scope.ctor_lists, leaf, &mut candidates);
        candidates.extend(self.imports.constructor_type_candidates(self.db, leaf));
        candidates
    }

    fn lookup_qualified_term(&self, name: &str) -> Option<Resolution<'db>> {
        self.contract
            .and_then(|contract| self.scope.contract_scope(contract))
            .and_then(|contract| contract.term_resolution(name))
            .or_else(|| self.scope.term_resolution(name))
            .or_else(|| self.imports.imported(self.db, Namespace::Term, name))
            .or_else(|| builtin_term(name))
    }

    fn lookup_unqualified_class_method(&self, name: &str) -> Option<Resolution<'db>> {
        let mut matches = self
            .scope
            .terms
            .iter()
            .filter(|entry| entry.name.rsplit('.').next() == Some(name))
            .filter_map(|entry| match &entry.resolution {
                Resolution::ClassMethod { .. } => Some(entry.resolution.clone()),
                _ => None,
            });
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn lookup_unique_visible_class_method(&self, name: &str) -> Option<Resolution<'db>> {
        let local = self
            .scope
            .terms
            .iter()
            .filter(|entry| entry.name.rsplit('.').next() == Some(name))
            .map(|entry| entry.resolution.clone());
        let imported = self
            .imports
            .candidate_names(self.db, Namespace::Term)
            .into_iter()
            .filter(|candidate| candidate.rsplit('.').next() == Some(name))
            .filter_map(|candidate| self.imports.imported(self.db, Namespace::Term, &candidate));

        let mut unique = None;
        for resolution in local.chain(imported) {
            let Resolution::ClassMethod {
                name: method_name, ..
            } = &resolution
            else {
                continue;
            };
            if method_name != name {
                continue;
            }
            if unique
                .as_ref()
                .is_some_and(|candidate| candidate != &resolution)
            {
                return None;
            }
            unique = Some(resolution);
        }
        unique
    }

    /// Defers `h.name(..)` to type checking when visible interfaces declare
    /// `name`: the type of `h` then picks the interface whose handle it is.
    fn interface_method_deferred(&self, name: &str) -> Option<Resolution<'db>> {
        let local = self
            .scope
            .terms
            .iter()
            .map(|entry| (entry.name.clone(), entry.resolution.clone()));
        let imported = self
            .imports
            .candidate_names(self.db, Namespace::Term)
            .into_iter()
            .filter_map(|candidate| {
                self.imports
                    .imported(self.db, Namespace::Term, &candidate)
                    .map(|resolution| (candidate, resolution))
            });
        let mut interfaces = Vec::new();
        for (path, resolution) in local.chain(imported) {
            let Resolution::ClassMethod {
                class,
                name: method_name,
            } = resolution
            else {
                continue;
            };
            let Some((qualifier, _)) = path.rsplit_once('.') else {
                continue;
            };
            if method_name != name || interfaces.contains(&class) {
                continue;
            }
            if matches!(
                self.lookup_type_entry(qualifier),
                Some(Resolution::Def {
                    def,
                    kind: DefResolutionKind::Interface,
                }) if def == class
            ) {
                interfaces.push(class);
            }
        }
        (!interfaces.is_empty()).then(|| Resolution::MethodDeferred {
            name: name.to_owned(),
            interfaces,
        })
    }

    fn lookup_ctor(&self, name: &str) -> Option<Resolution<'db>> {
        match self.lookup_qualified_term(name) {
            Some(res @ Resolution::Ctor { .. })
            | Some(res @ Resolution::Builtin(BuiltinKind::Constructor(_))) => Some(res),
            _ => None,
        }
    }

    fn lookup_local(&self, name: &str) -> Option<Resolution<'db>> {
        self.local_binding(name)
            .map(|(resolution, _)| resolution.clone())
    }

    fn local_binding(&self, name: &str) -> Option<&(Resolution<'db>, Span<'db>)> {
        self.local_scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
    }

    fn lookup_field(&self, name: &str) -> Option<Resolution<'db>> {
        self.contract
            .and_then(|contract| self.scope.contract_scope(contract))
            .and_then(|contract| contract.field_resolution(name))
    }

    /// Resolves a type-namespace name in an expression. An interface's name
    /// there denotes its class, as in the qualified call `I.f(h)`.
    fn lookup_type(&self, name: &str) -> Option<Resolution<'db>> {
        self.lookup_type_entry(name)
            .map(|resolution| match resolution {
                Resolution::Def {
                    def,
                    kind: DefResolutionKind::Interface,
                } => Resolution::Def {
                    def,
                    kind: DefResolutionKind::Class,
                },
                resolution => resolution,
            })
    }

    fn lookup_type_entry(&self, name: &str) -> Option<Resolution<'db>> {
        self.type_vars
            .iter()
            .rev()
            .find(|var| ident_text_str(self.db, &var.name) == name)
            .map(|var| {
                Resolution::Local(LocalBinding::TypeVar(TypeVarId {
                    owner: var.owner,
                    index: var.index,
                    name: name.to_owned(),
                }))
            })
            .or_else(|| {
                self.contract
                    .and_then(|contract| self.scope.contract_scope(contract))
                    .and_then(|contract| contract.type_resolution(name))
            })
            .or_else(|| self.scope.type_resolution(name))
            .or_else(|| self.imports.imported(self.db, Namespace::Type, name))
            .or_else(|| builtin_type_or_class(name))
            .or_else(|| {
                self.imports
                    .may_contain_unknown_unqualified(self.db, Namespace::Type, name)
                    .then_some(Resolution::Err)
            })
    }

    fn lookup_module(&self, name: &str) -> Option<Resolution<'db>> {
        self.scope
            .module_resolution(name)
            .or_else(|| self.imports.imported(self.db, Namespace::Module, name))
    }

    fn has_constructor_leaf(&self, leaf: &str) -> bool {
        self.has_user_constructor_leaf(leaf)
            || matches!(
                builtin_term(leaf),
                Some(Resolution::Builtin(BuiltinKind::Constructor(_)))
            )
    }

    /// Returns whether any user-declared constructor in scope has this leaf
    /// name, excluding the builtin (primitive) constructors.
    ///
    /// Unqualified references to such constructors are rejected with `SC0106`,
    /// while primitive constructors stay legal unqualified.
    fn has_user_constructor_leaf(&self, leaf: &str) -> bool {
        self.contract
            .and_then(|contract| self.scope.contract_scope(contract))
            .is_some_and(|contract| contract.has_constructor_leaf(leaf))
            || self.scope.has_constructor_leaf(leaf)
            || self.imports.has_constructor_leaf(self.db, leaf)
    }

    fn same_name_constructor_resolution(&self, name: &str) -> Option<Resolution<'db>> {
        self.lookup_ctor(&qualify(name, name))
    }

    fn is_namespace_qualifier(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> bool {
        let Some(path) = expr_path(self.db, body, expr) else {
            return false;
        };
        let Some(first) = path.first() else {
            return false;
        };
        if self.lookup_local(first).is_some()
            || (path.len() == 1 && self.lookup_field(first).is_some())
        {
            return false;
        }
        if self.lookup_type(first).is_some() || self.lookup_module(first).is_some() {
            return true;
        }

        if self.lookup_local(first).is_some()
            || self.lookup_field(first).is_some()
            || self.lookup_qualified_term(first).is_some()
            || self.lookup_unqualified_class_method(first).is_some()
            || self.same_name_constructor_resolution(first).is_some()
        {
            return false;
        }

        // A path-shaped expression whose base is still unresolved is not a
        // bare term lookup. Resolve it as a qualifier so typed diagnostics do
        // not expose its first segment as an auto-importable term. If the base
        // later becomes a value, the checks above keep ordinary member access
        // on the value-expression path.
        true
    }

    fn add_local(
        &mut self,
        ident: &SpannedElem<'db, Ident<'db>>,
        resolution: Resolution<'db>,
        introduced_after: Span<'db>,
    ) {
        let name = ident_text_str(self.db, ident);
        if let Some(scope) = self.scope_spans.last() {
            self.map.scoped_bindings.push(ScopedBodyBinding {
                name: name.to_owned(),
                resolution: resolution.clone(),
                scope: *scope,
                introduced_after,
            });
        }
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.insert(name.to_owned(), (resolution, ident.span(self.db)));
        } else {
            let mut scope = FxHashMap::default();
            scope.insert(name.to_owned(), (resolution, ident.span(self.db)));
            self.local_scopes.push(scope);
        }
    }

    pub(super) fn add_param(
        &mut self,
        body: FuncBody<'db>,
        index: usize,
        name: &SpannedElem<'db, Ident<'db>>,
    ) {
        self.add_local(
            name,
            Resolution::Param(ParamId {
                body,
                index: ParamIndex::from_usize(index),
            }),
            name.span(self.db),
        );
    }

    pub(super) fn with_scope(&mut self, span: Span<'db>, f: impl FnOnce(&mut Self)) {
        self.local_scopes.push(FxHashMap::default());
        self.scope_spans.push(span);
        f(self);
        self.scope_spans.pop();
        self.local_scopes.pop();
    }

    pub(super) fn with_type_vars(
        &mut self,
        vars: &[TypeVarBinding<'db>],
        f: impl FnOnce(&mut Self),
    ) {
        let old_len = self.type_vars.len();
        self.type_vars.extend_from_slice(vars);
        f(self);
        self.type_vars.truncate(old_len);
    }
}
