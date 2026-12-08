use super::*;

pub fn emit_module<'db>(
    db: &'db dyn hir_ty::Db,
    module: &MonoModule<'db>,
    options: EmitOptions,
) -> EmitOutput<'db> {
    Emitter::new(db, module, options).emit(module)
}

impl<'db> Emitter<'db> {
    fn new(db: &'db dyn hir_ty::Db, module: &MonoModule<'db>, options: EmitOptions) -> Self {
        let hir_module = parse_file_to_hir(db, module.module.file(db)).module(db);
        Self {
            db,
            module: hir_module,
            _options: options,
            diagnostics: Vec::new(),
            scopes: ScopeStack::new_root(BTreeMap::new()),
            function_names: BTreeSet::new(),
            layout_stack: Vec::new(),
            layout_finiteness: layout_finiteness::LayoutFiniteness::default(),
            predeclared_lets: Vec::new(),
            string_literals: BTreeMap::new(),
            next_string_literal: 0,
            revert_literals: BTreeMap::new(),
            next_revert_literal: 0,
            storage_array_index_used: false,
            fresh: 0,
            binders: Vec::new(),
            binder_scope: None,
            source_names: BTreeMap::new(),
            helper_names: BTreeSet::new(),
        }
    }

    fn emit(mut self, module: &MonoModule<'db>) -> EmitOutput<'db> {
        let span = self.module.span(self.db);
        let mut functions = BTreeMap::<String, Function<'db>>::new();
        let mut contracts = Vec::new();
        self.function_names = module
            .items
            .iter()
            .filter_map(|item| match item {
                MonoItem::Function(function) => Some(function.name.clone()),
                _ => None,
            })
            .collect();
        for item in &module.items {
            match item {
                MonoItem::Function(function) => {
                    let function = self.emit_function(function);
                    functions.insert(function.name.as_str().to_owned(), function);
                }
                MonoItem::Contract(contract) => contracts.push(contract.clone()),
                MonoItem::Adt(_) => {}
            }
        }
        // String materializers are registered while ordinary functions are
        // emitted. Add them to the same function table afterwards so the
        // existing reachability pass copies each helper into every deployment
        // or runtime object that calls it. Object-less programs retain them in
        // their top-level function list.
        let string_literals = self
            .string_literals
            .iter()
            .map(|(bytes, helper)| (bytes.clone(), helper.clone()))
            .collect::<Vec<_>>();
        for (bytes, helper) in string_literals {
            let function = self.string_literal_function(helper.span, &helper.name, &bytes);
            functions.insert(helper.name, function);
        }
        let revert_literals = self
            .revert_literals
            .iter()
            .map(|(message, helper)| (message.clone(), helper.clone()))
            .collect::<Vec<_>>();
        for (message, helper) in revert_literals {
            let function = self.revert_literal_function(helper.span, &helper.name, message);
            functions.insert(helper.name, function);
        }
        if self.storage_array_index_used {
            let function = self.storage_array_slot_function(span, STORAGE_ARRAY_SLOT_HELPER);
            functions.insert(STORAGE_ARRAY_SLOT_HELPER.to_owned(), function);
        }

        let program = if contracts.is_empty() {
            Program {
                span,
                entry_points: module
                    .entry_points
                    .iter()
                    .cloned()
                    .map(Into::into)
                    .collect(),
                functions: functions.into_values().collect(),
                objects: Vec::new(),
                debug: DebugTables {
                    binders: std::mem::take(&mut self.binders),
                    source_names: std::mem::take(&mut self.source_names),
                    helper_names: std::mem::take(&mut self.helper_names),
                    ..DebugTables::default()
                },
            }
        } else {
            let all_functions = functions.values().cloned().collect::<Vec<_>>();
            let objects = contracts
                .iter()
                .map(|contract| self.emit_contract(contract, &all_functions))
                .collect();
            let mut debug = DebugTables {
                binders: std::mem::take(&mut self.binders),
                source_names: std::mem::take(&mut self.source_names),
                helper_names: std::mem::take(&mut self.helper_names),
                ..DebugTables::default()
            };
            for contract in &contracts {
                let facts = self.contract_field_facts(contract);
                debug.contracts.insert(contract.name.clone(), facts);
            }
            Program {
                span,
                entry_points: Vec::new(),
                functions: Vec::new(),
                objects,
                debug,
            }
        };

        prune_emit_diagnostics(self.db, &mut self.diagnostics);
        EmitOutput {
            program,
            diagnostics: self.diagnostics,
        }
    }

    fn emit_function(&mut self, function: &MonoFunction<'db>) -> Function<'db> {
        let generated = self.generated_reason(function);
        if let Some(name) = self.source_function_name(function) {
            self.source_names.insert(function.name.clone(), name);
        } else if generated.is_none() && !function.name.starts_with(LIFTED_LAMBDA_BASE) {
            self.helper_names.insert(function.name.clone());
        }
        self.binder_scope = generated.is_none().then_some(function.span);
        let emitted = self.with_scope(|this| {
            let args = function
                .params
                .iter()
                .filter_map(|param| {
                    if param.mode.is_comptime() {
                        this.push(
                            param.span,
                            EmitDiagnosticKind::UnsupportedMonoConstruct {
                                construct: format!("comptime parameter `{}`", param.name),
                            },
                        );
                        return None;
                    }
                    let ty = this.hull_ty(param.ty.ty(), param.span);
                    Some(Arg {
                        span: param.span,
                        name: param.name.clone().into(),
                        ty,
                        binder: this.param_binder(function, param),
                    })
                })
                .collect::<Vec<_>>();
            let ret = this.hull_ty(function.ret.ty(), function.span);
            let body = this.emit_stmts(&function.body);
            Function {
                span: function.span,
                generated,
                name: function.name.clone().into(),
                args,
                ret,
                body,
            }
        });
        self.binder_scope = None;
        emitted
    }

    /// The binding of a parameter, which is declared before the body. The
    /// parameters that a lifted lambda gains for the variables it captures carry
    /// the span of a use inside the body instead: they are copies of variables
    /// of the enclosing function, not bindings of this function's source, so
    /// they are not listed.
    fn param_binder(
        &mut self,
        function: &MonoFunction<'db>,
        param: &MonoParam<'db>,
    ) -> DebugBinder {
        let at = param.span.resolve_to_absolute(self.db);
        let used_in_body = function.body.iter().any(|stmt| {
            if stmt.span == function.span {
                return false;
            }
            let stmt = stmt.span.resolve_to_absolute(self.db);
            stmt.file == at.file
                && stmt.start.as_u32() <= at.start.as_u32()
                && at.end.as_u32() <= stmt.end.as_u32()
        });
        if used_in_body {
            return DebugBinder::default();
        }
        self.source_binder(&param.name, param.span, param.ty.ty())
    }

    /// The span of the first whole-word occurrence of `name` in `span`'s text.
    fn identifier_span(&self, name: &str, span: Span<'db>) -> Option<Span<'db>> {
        let absolute = span.resolve_to_absolute(self.db);
        let text = absolute.file.content(self.db).as_deref()?;
        let region = text.get(absolute.start.as_usize()..absolute.end.as_usize())?;
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let at = region.match_indices(name).map(|(at, _)| at).find(|&at| {
            !region[..at].chars().next_back().is_some_and(is_word)
                && !region[at + name.len()..]
                    .chars()
                    .next()
                    .is_some_and(is_word)
        })?;
        let begin = span.begin().as_u32() + at as u32;
        Some(Span::new(
            span.anchor(),
            hir::diag::Offset::new(begin),
            hir::diag::Offset::new(begin + name.len() as u32),
        ))
    }

    /// The name that the source gives the function, which is not the name of
    /// its specialization: the method for a method of an instance or a derived
    /// method, else the name of the declaration. A function that has no
    /// declaration of its own, such as a lifted lambda, has none. A name that is
    /// empty is no name.
    fn source_function_name(&self, function: &MonoFunction<'db>) -> Option<String> {
        let name = match &function.origin {
            MonoFunctionOrigin::InstanceMethod { method, .. }
            | MonoFunctionOrigin::DerivedGeneric { method, .. }
            | MonoFunctionOrigin::DerivedClass { method, .. } => Some(method.clone()),
            _ => function.source.and_then(|def| def.name(self.db)),
        };
        name.filter(|name| !name.is_empty())
    }

    /// Why the compiler, not source text, made this function, if it did.
    fn generated_reason(&self, function: &MonoFunction<'db>) -> Option<GeneratedReason> {
        match function.origin {
            MonoFunctionOrigin::DerivedGeneric { .. }
            | MonoFunctionOrigin::DerivedClass { .. }
            | MonoFunctionOrigin::StructAccessor => Some(GeneratedReason::Derived),
            // The dispatcher of a join of function values is located at the
            // choice that it serves, which is a whole statement (an `if`, a
            // loop, a `match` or a declaration); no text of it says the dispatch.
            MonoFunctionOrigin::JoinDispatcher => Some(GeneratedReason::FunctionChoice),
            // The constructor-argument decoder is made by the compiler for
            // the whole constructor, like the deployment entry that calls it.
            _ if function
                .source
                .and_then(|def| hir_ty::contract_overlay_backend_name(self.db, def))
                == Some("copy_arguments_for_constructor") =>
            {
                Some(GeneratedReason::Entry)
            }
            _ => None,
        }
    }

    /// Marks a source binding for debug information, when it may be listed. The
    /// function must be the source's own (not generated); the name must be the
    /// source's, since every name the compiler makes contains `$`, which no Core
    /// identifier does; and the declaration must lie in the function's own text.
    /// A binding declared elsewhere, as in a function that specialization
    /// inlined here, is left out: where it is visible is not known here.
    pub(super) fn source_binder(
        &mut self,
        name: &str,
        declaration: Span<'db>,
        ty: SemTy<'db>,
    ) -> DebugBinder {
        let Some(scope) = self.binder_scope else {
            return DebugBinder::default();
        };
        if name.contains('$') {
            return DebugBinder::default();
        }
        // A parameter's span covers its type too, so the identifier is found in
        // the text. Without the text, or without the name in it, nothing is
        // listed: a wrong declaration range is worse than a missing binding.
        let Some(declaration) = self.identifier_span(name, declaration) else {
            return DebugBinder::default();
        };
        let outer = scope.resolve_to_absolute(self.db);
        let inner = declaration.resolve_to_absolute(self.db);
        if outer.file != inner.file
            || inner.start.as_u32() < outer.start.as_u32()
            || inner.end.as_u32() > outer.end.as_u32()
        {
            return DebugBinder::default();
        }
        let id = BinderId(self.binders.len() as u32);
        self.binders.push(SourceBinder {
            name: name.to_owned(),
            declaration,
            function: scope,
            ty,
        });
        DebugBinder(Some(id))
    }

    pub(super) fn emit_stmts(&mut self, stmts: &[MonoStmt<'db>]) -> Vec<Stmt<'db>> {
        stmts.iter().flat_map(|stmt| self.emit_stmt(stmt)).collect()
    }

    fn emit_stmt(&mut self, stmt: &MonoStmt<'db>) -> Vec<Stmt<'db>> {
        match &stmt.kind {
            MonoStmtKind::Let { id, init, .. } => {
                let declared = self.declared_let_ty(stmt);
                if let Some(predeclared) = self
                    .predeclared_lets
                    .iter()
                    .find(|predeclared| predeclared.declaration == DeclarationId::of(stmt))
                    .cloned()
                {
                    // The declaration was hoisted ahead of control flow. Evaluate the
                    // initializer before exposing the source name, then assign the
                    // unique backend local so an outer local or storage field with
                    // the same spelling remains visible to the initializer.
                    let mut out = Vec::new();
                    let rhs = match init {
                        Some(init) => self.emit_expr(init),
                        None => {
                            // Hoisting changes storage lifetime, not declaration
                            // execution. A no-initializer let resets to its type's
                            // default on every execution, including loop iterations.
                            // Keep that operation in Hull's existing Let semantics.
                            let default = self.fresh_temp("let_default");
                            out.push(Stmt {
                                span: stmt.span,
                                kind: StmtKind::Let {
                                    name: default.clone().into(),
                                    ty: predeclared.ty.clone(),
                                    binds: DebugBinder::default(),
                                },
                            });
                            Expr::var(stmt.span, default, predeclared.ty.clone())
                        }
                    };
                    let binds = self.source_binder(&id.name, id.span, id.ty.ty());
                    let local = Expr::var(id.span, predeclared.backend_name, predeclared.ty);
                    self.bind_expr(id.name.clone(), local.clone());
                    out.push(Stmt {
                        span: stmt.span,
                        kind: StmtKind::Assign {
                            lhs: local,
                            rhs,
                            binds,
                        },
                    });
                    return out;
                }
                let binds = self.source_binder(&id.name, id.span, id.ty.ty());
                let mut out = Vec::new();
                if let Some(init) = init {
                    // The initializer is resolved in the pre-binder scope. Materialize it
                    // before declaring the source name so downstream name-based lowering
                    // cannot capture a same-named outer local or storage field.
                    let rhs = self.emit_expr(init);
                    let captured_init = expr_reads_var(&rhs, &id.name).then(|| {
                        let temp = self.fresh_temp("let_init");
                        out.push(Stmt {
                            span: stmt.span,
                            kind: StmtKind::Let {
                                name: temp.clone().into(),
                                ty: declared.clone(),
                                binds: DebugBinder::default(),
                            },
                        });
                        out.push(Stmt {
                            span: stmt.span,
                            kind: StmtKind::Assign {
                                lhs: Expr::var(stmt.span, temp.clone(), declared.clone()),
                                rhs: rhs.clone(),
                                binds: DebugBinder::default(),
                            },
                        });
                        temp
                    });
                    out.push(Stmt {
                        span: stmt.span,
                        kind: StmtKind::Let {
                            name: id.name.clone().into(),
                            ty: declared.clone(),
                            binds: DebugBinder::default(),
                        },
                    });
                    out.push(Stmt {
                        span: stmt.span,
                        kind: StmtKind::Assign {
                            lhs: Expr::var(stmt.span, id.name.clone(), declared.clone()),
                            rhs: captured_init
                                .map(|temp| Expr::var(stmt.span, temp, declared.clone()))
                                .unwrap_or(rhs),
                            binds,
                        },
                    });
                } else {
                    out.push(Stmt {
                        span: stmt.span,
                        kind: StmtKind::Let {
                            name: id.name.clone().into(),
                            ty: declared.clone(),
                            binds,
                        },
                    });
                }
                self.bind_expr(
                    id.name.clone(),
                    Expr::var(id.span, id.name.clone(), declared.clone()),
                );
                out
            }
            MonoStmtKind::Return(expr) => {
                let expr = expr
                    .as_ref()
                    .map(|expr| self.emit_expr(expr))
                    .unwrap_or_else(|| Expr::unit(stmt.span));
                vec![Stmt {
                    span: stmt.span,
                    kind: StmtKind::Return(expr),
                }]
            }
            MonoStmtKind::Expr(expr) => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Expr(self.emit_expr(expr)),
            }],
            MonoStmtKind::Assign {
                op: AssignOp::Plain,
                lhs,
                rhs,
            } => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Assign {
                    binds: DebugBinder::default(),
                    lhs: self.emit_expr(lhs),
                    rhs: self.emit_expr(rhs),
                },
            }],
            MonoStmtKind::Assign {
                op: AssignOp::Add,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "add", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::Sub,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "sub", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::Mul,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "mul", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::Div,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "div", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::BitXor,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "xor", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::BitAnd,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "and", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::BitOr,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "or", rhs),
            MonoStmtKind::Assign {
                op: AssignOp::Mod,
                lhs,
                rhs,
            } => self.emit_assign_op(stmt.span, lhs, "mod", rhs),
            MonoStmtKind::Match { scrutinees, arms } => {
                self.emit_match(stmt.span, scrutinees, arms)
            }
            MonoStmtKind::If {
                cond,
                then_body,
                else_body,
            } => self.emit_if_stmt(stmt.span, cond, then_body, else_body.as_deref()),
            MonoStmtKind::Block(body) => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Block(self.with_scope(|this| this.emit_stmts(body))),
            }],
            MonoStmtKind::Assembly(body) => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Assembly(self.resolve_assembly_bindings(body)),
            }],
            MonoStmtKind::For {
                init,
                cond,
                post,
                body,
            } => {
                // Loop scopes are explicit blocks in Mono. The initializer
                // executes once in the enclosing scope, while declarations in
                // transparent regions retain their conditional initialization.
                let mut out = self.emit_stmts(init);
                let predeclared = self.predeclared_lets.len();
                out.extend(self.predeclare_control_flow_locals(&[post, body]));
                // Resolve in frontend order: init, condition, post, body.
                // A body declaration must not rebind an earlier condition or
                // post expression even though those execute again at runtime.
                let cond = self.emit_expr(cond);
                let post = self.emit_stmts(post);
                let body = self.emit_stmts(body);
                self.predeclared_lets.truncate(predeclared);
                out.push(Stmt {
                    span: stmt.span,
                    kind: StmtKind::For {
                        init: Vec::new(),
                        cond,
                        post,
                        body,
                    },
                });
                out
            }
            MonoStmtKind::Break => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Break,
            }],
            MonoStmtKind::Continue => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Continue,
            }],
            MonoStmtKind::Error => vec![Stmt {
                span: stmt.span,
                kind: StmtKind::Revert("error statement".to_owned()),
            }],
        }
    }

    fn emit_assign_op(
        &mut self,
        span: Span<'db>,
        lhs: &MonoExpr<'db>,
        callee: &str,
        rhs: &MonoExpr<'db>,
    ) -> Vec<Stmt<'db>> {
        let lhs_expr = self.emit_expr(lhs);
        let rhs_expr = self.emit_expr(rhs);
        let call = Expr {
            span,
            ty: lhs_expr.ty.clone(),
            kind: ExprKind::Call {
                callee: callee.to_owned().into(),
                args: vec![lhs_expr.clone(), rhs_expr],
            },
        };
        vec![Stmt {
            span,
            kind: StmtKind::Assign {
                binds: DebugBinder::default(),
                lhs: lhs_expr,
                rhs: call,
            },
        }]
    }

    fn declared_let_ty(&mut self, stmt: &MonoStmt<'db>) -> Ty<'db> {
        let MonoStmtKind::Let { id, ty, init, .. } = &stmt.kind else {
            unreachable!("declared_let_ty requires a let statement");
        };
        match ty {
            Some(ty) => self.hull_ty(ty.ty(), stmt.span),
            None if init.is_none() && sem_ty_needs_untyped_word_default(self.db, id.ty.ty()) => {
                Ty::word(stmt.span)
            }
            None => self.hull_ty(id.ty.ty(), stmt.span),
        }
    }

    fn emit_if_stmt(
        &mut self,
        span: Span<'db>,
        cond: &MonoExpr<'db>,
        then_body: &[MonoStmt<'db>],
        else_body: Option<&[MonoStmt<'db>]>,
    ) -> Vec<Stmt<'db>> {
        let target = self.hull_ty(cond.ty.ty(), cond.span);
        let scrutinee = self.emit_expr(cond);
        let predeclared = self.predeclared_lets.len();
        let mut out =
            self.predeclare_control_flow_locals(&[then_body, else_body.unwrap_or_default()]);

        // Branch scopes are explicit blocks in Mono. Emit the transparent
        // regions in traversal order; their nested blocks restore bindings
        // before another branch or a following statement is emitted.
        let then_stmts = self.emit_stmts(then_body);
        let else_stmts = else_body
            .map(|body| self.emit_stmts(body))
            .unwrap_or_default();
        self.predeclared_lets.truncate(predeclared);
        out.push(Stmt {
            span,
            kind: StmtKind::Match {
                target,
                scrutinee,
                alts: vec![
                    Alt {
                        span,
                        pat: Pat {
                            span,
                            kind: PatKind::Con(Con::Inr),
                        },
                        binder: self.fresh_alt().into(),
                        body: then_stmts,
                    },
                    Alt {
                        span,
                        pat: Pat {
                            span,
                            kind: PatKind::Con(Con::Inl),
                        },
                        binder: self.fresh_alt().into(),
                        body: else_stmts,
                    },
                ],
                condition: DebugCondition(Some(cond.span)),
            },
        });
        out
    }

    /// Give declarations in transparent control-flow regions an enclosing
    /// runtime local without crossing explicit lexical block boundaries.
    fn predeclare_control_flow_locals(&mut self, bodies: &[&[MonoStmt<'db>]]) -> Vec<Stmt<'db>> {
        let mut leaking_lets = Vec::new();
        for body in bodies {
            collect_leaking_let_stmts(body, &mut leaking_lets);
        }
        let mut out = Vec::new();
        for let_stmt in leaking_lets {
            if self
                .predeclared_lets
                .iter()
                .any(|predeclared| predeclared.declaration == DeclarationId::of(let_stmt))
            {
                continue;
            }
            let ty = self.declared_let_ty(let_stmt);
            let backend_name = self.fresh_temp("if_local");
            self.predeclared_lets.push(PredeclaredLet {
                declaration: DeclarationId::of(let_stmt),
                backend_name: backend_name.clone(),
                ty: ty.clone(),
            });
            out.push(Stmt {
                span: let_stmt.span,
                kind: StmtKind::Let {
                    binds: DebugBinder::default(),
                    name: backend_name.into(),
                    ty,
                },
            });
        }
        out
    }

    pub(super) fn emit_expr(&mut self, expr: &MonoExpr<'db>) -> Expr<'db> {
        if let Some(message) = revert_literal_call(expr) {
            let helper = self.register_revert_literal(expr.span, message);
            let ty = self.hull_ty(expr.ty.ty(), expr.span);
            return Expr {
                span: expr.span,
                ty,
                kind: ExprKind::Call {
                    callee: helper.into(),
                    args: Vec::new(),
                },
            };
        }
        if is_revert_literal_call(expr) {
            self.push(
                expr.span,
                EmitDiagnosticKind::UnsupportedMonoConstruct {
                    construct: "non-literal revertLit call".to_owned(),
                },
            );
            return Expr::unit(expr.span);
        }
        if let MonoExprKind::Var(id) = &expr.kind {
            if let Some(expr) = self.lookup_expr(&id.name) {
                return expr;
            }
            let ty = self.hull_ty(expr.ty.ty(), expr.span);
            return Expr {
                span: expr.span,
                ty,
                kind: ExprKind::Var(id.name.clone().into()),
            };
        }
        let ty = self.hull_ty(expr.ty.ty(), expr.span);
        if let MonoExprKind::Call { args, origin, .. } = &expr.kind
            && matches!(
                origin,
                MonoCallOrigin::Builtin(MonoIntrinsic::MemStringFromLit)
            )
        {
            if let [arg] = args.as_slice()
                && let Some(bytes) = decoded_string_literal(arg)
            {
                let helper = self.register_string_literal(expr.span, bytes);
                return Expr {
                    span: expr.span,
                    ty,
                    kind: ExprKind::Call {
                        callee: helper.into(),
                        args: Vec::new(),
                    },
                };
            }
            self.push(
                expr.span,
                EmitDiagnosticKind::UnsupportedMonoConstruct {
                    construct: "non-literal memStringFromLit call".to_owned(),
                },
            );
            return Expr {
                span: expr.span,
                ty,
                kind: ExprKind::Call {
                    callee: "unsupported".into(),
                    args: Vec::new(),
                },
            };
        }
        match &expr.kind {
            MonoExprKind::Var(_) => unreachable!("variable expressions return above"),
            MonoExprKind::Lit(lit) => self.emit_lit(expr.span, lit),
            MonoExprKind::Tuple(elems) => {
                let elems = elems
                    .iter()
                    .map(|elem| self.emit_expr(elem))
                    .collect::<Vec<_>>();
                product_expr(expr.span, ty, elems)
            }
            MonoExprKind::Call {
                callee,
                args,
                origin,
            } => Expr {
                span: expr.span,
                ty,
                kind: ExprKind::Call {
                    callee: call_name(origin, &callee.name).into(),
                    args: args.iter().map(|arg| self.emit_expr(arg)).collect(),
                },
            },
            MonoExprKind::Con { ctor, args } => self.emit_constructor(expr, ctor, args),
            MonoExprKind::BinOp { lhs, op, rhs } => self.emit_bin_op(expr.span, ty, lhs, *op, rhs),
            MonoExprKind::UnaryOp { op, expr: inner } => {
                self.emit_unary_op(expr.span, ty, *op, inner)
            }
            MonoExprKind::StorageIndex { .. } if sem_ty_is_storage_ref(self.db, expr.ty.ty()) => {
                self.emit_storage_slot_expr(expr)
            }
            MonoExprKind::StorageIndex { .. } => Expr {
                span: expr.span,
                ty,
                kind: ExprKind::Call {
                    callee: STORAGE_INDEX_READ.into(),
                    args: vec![self.emit_storage_slot_expr(expr)],
                },
            },
            MonoExprKind::TypeAnnot { expr: inner, .. } => self.emit_expr(inner),
            MonoExprKind::Proxy(_) if hull_ty_word_slots(&ty) == Some(0) => Expr::unit(expr.span),
            MonoExprKind::Match { scrutinee, arms } => {
                self.emit_match_expr(expr, &ty, scrutinee, arms)
            }
            MonoExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => Expr {
                span: expr.span,
                ty: ty.clone(),
                kind: ExprKind::If {
                    target: ty,
                    cond: Box::new(self.emit_expr(cond)),
                    then_expr: Box::new(self.emit_expr(then_expr)),
                    else_expr: Box::new(self.emit_expr(else_expr)),
                },
            },
            MonoExprKind::ClosureDispatch { callee, args } => {
                if let Some(callee_name) = self.closure_callee_name(callee) {
                    Expr {
                        span: expr.span,
                        ty,
                        kind: ExprKind::Call {
                            callee: callee_name.into(),
                            args: args.iter().map(|arg| self.emit_expr(arg)).collect(),
                        },
                    }
                } else {
                    self.push(
                        expr.span,
                        EmitDiagnosticKind::UnsupportedMonoConstruct {
                            construct: mono_expr_name(&expr.kind).to_owned(),
                        },
                    );
                    Expr {
                        span: expr.span,
                        ty,
                        kind: ExprKind::Call {
                            callee: "unsupported".into(),
                            args: Vec::new(),
                        },
                    }
                }
            }
            MonoExprKind::Field { base, field } => {
                if let Ok(index) = field.parse::<usize>() {
                    let fields = sem_product_fields(self.db, base.ty.ty())
                        .into_iter()
                        .map(|field_ty| self.hull_ty(field_ty, base.span))
                        .collect::<Vec<_>>();
                    let base = self.emit_expr(base);
                    if let Some(field_expr) = product_field_exprs(base, &fields).get(index).cloned()
                    {
                        field_expr
                    } else {
                        self.push(
                            expr.span,
                            EmitDiagnosticKind::UnsupportedMonoConstruct {
                                construct: mono_expr_name(&expr.kind).to_owned(),
                            },
                        );
                        Expr {
                            span: expr.span,
                            ty,
                            kind: ExprKind::Call {
                                callee: "unsupported".into(),
                                args: Vec::new(),
                            },
                        }
                    }
                } else {
                    self.push(
                        expr.span,
                        EmitDiagnosticKind::UnsupportedMonoConstruct {
                            construct: mono_expr_name(&expr.kind).to_owned(),
                        },
                    );
                    Expr {
                        span: expr.span,
                        ty,
                        kind: ExprKind::Call {
                            callee: "unsupported".into(),
                            args: Vec::new(),
                        },
                    }
                }
            }
            MonoExprKind::Index { .. }
            | MonoExprKind::Proxy(_)
            | MonoExprKind::Lambda { .. }
            | MonoExprKind::Error => {
                self.push(
                    expr.span,
                    EmitDiagnosticKind::UnsupportedMonoConstruct {
                        construct: mono_expr_name(&expr.kind).to_owned(),
                    },
                );
                Expr {
                    span: expr.span,
                    ty,
                    kind: ExprKind::Call {
                        callee: "unsupported".into(),
                        args: Vec::new(),
                    },
                }
            }
        }
    }

    fn emit_match_expr(
        &mut self,
        expr: &MonoExpr<'db>,
        ty: &Ty<'db>,
        scrutinee: &MonoExpr<'db>,
        arms: &[MonoExprArm<'db>],
    ) -> Expr<'db> {
        // Mono expression matches currently reach Hull as the pre-typecheck
        // lowering for `if` expressions. General expression-match lowering
        // needs a language-spec decision about branch result sequencing and
        // exhaustiveness before this backend should grow a broader lowering.
        let Some((then_expr, else_expr)) = bool_match_expr_arms(self.db, arms) else {
            self.push(
                expr.span,
                EmitDiagnosticKind::UnsupportedMonoConstruct {
                    construct: "expression match".to_owned(),
                },
            );
            return Expr {
                span: expr.span,
                ty: ty.clone(),
                kind: ExprKind::Call {
                    callee: "unsupported".into(),
                    args: Vec::new(),
                },
            };
        };
        Expr {
            span: expr.span,
            ty: ty.clone(),
            kind: ExprKind::If {
                target: ty.clone(),
                cond: Box::new(self.emit_expr(scrutinee)),
                then_expr: Box::new(self.emit_expr(then_expr)),
                else_expr: Box::new(self.emit_expr(else_expr)),
            },
        }
    }

    fn closure_callee_name(&self, callee: &MonoExpr<'db>) -> Option<String> {
        let name = match &callee.kind {
            MonoExprKind::Var(id) => &id.name,
            MonoExprKind::Lambda { name, .. } => name,
            MonoExprKind::TypeAnnot { expr, .. } => return self.closure_callee_name(expr),
            _ => return None,
        };
        self.function_names.contains(name).then(|| name.clone())
    }

    fn emit_lit(&mut self, span: Span<'db>, lit: &LitKind) -> Expr<'db> {
        match lit {
            LitKind::Number(value) | LitKind::Hex(value) => Expr::word(span, wrap_lit_text(value)),
            LitKind::String(value) => {
                self.push(
                    span,
                    EmitDiagnosticKind::UnsupportedLiteral {
                        literal: value.clone(),
                    },
                );
                Expr::word(span, "0")
            }
            LitKind::Error => Expr::word(span, "0"),
        }
    }

    fn register_string_literal(&mut self, span: Span<'db>, bytes: Vec<u8>) -> String {
        if let Some(helper) = self.string_literals.get(&bytes) {
            return helper.name.clone();
        }
        let name = loop {
            let name = format!("__strlit_{}", self.next_string_literal);
            self.next_string_literal += 1;
            if self.function_names.insert(name.clone()) {
                break name;
            }
        };
        self.string_literals.insert(
            bytes,
            StringLiteralHelper {
                span,
                name: name.clone(),
            },
        );
        name
    }

    fn register_revert_literal(&mut self, span: Span<'db>, message: String) -> String {
        if let Some(helper) = self.revert_literals.get(&message) {
            return helper.name.clone();
        }
        let name = loop {
            let name = format!("__revertlit_{}", self.next_revert_literal);
            self.next_revert_literal += 1;
            if self.function_names.insert(name.clone()) {
                break name;
            }
        };
        self.revert_literals.insert(
            message,
            RevertLiteralHelper {
                span,
                name: name.clone(),
            },
        );
        name
    }

    fn revert_literal_function(
        &self,
        span: Span<'db>,
        name: &str,
        message: String,
    ) -> Function<'db> {
        Function {
            span,
            generated: Some(GeneratedReason::Literal),
            name: name.into(),
            args: Vec::new(),
            ret: Ty::unit(span),
            body: vec![Stmt {
                span,
                kind: StmtKind::Revert(message),
            }],
        }
    }

    fn string_literal_function(&self, span: Span<'db>, name: &str, bytes: &[u8]) -> Function<'db> {
        let (words, total) = string_literal_layout(bytes);
        let pointer = "p";
        let mut assembly = vec![
            self.yul_assign(
                span,
                pointer,
                self.yul_call(span, "mload", vec![self.yul_number(span, "0x40")]),
            ),
            self.yul_expr_stmt(
                span,
                self.yul_call(
                    span,
                    "mstore",
                    vec![
                        self.yul_ident_expr(span, pointer),
                        self.yul_number(span, bytes.len().to_string()),
                    ],
                ),
            ),
        ];
        assembly.extend(words.into_iter().enumerate().map(|(index, word)| {
            let offset = 32 * (index + 1);
            self.yul_expr_stmt(
                span,
                self.yul_call(
                    span,
                    "mstore",
                    vec![
                        self.yul_call(
                            span,
                            "add",
                            vec![
                                self.yul_ident_expr(span, pointer),
                                self.yul_number(span, offset.to_string()),
                            ],
                        ),
                        self.yul_number(span, word),
                    ],
                ),
            )
        }));
        assembly.push(self.yul_expr_stmt(
            span,
            self.yul_call(
                span,
                "mstore",
                vec![
                    self.yul_number(span, "0x40"),
                    self.yul_call(
                        span,
                        "add",
                        vec![
                            self.yul_ident_expr(span, pointer),
                            self.yul_number(span, total.to_string()),
                        ],
                    ),
                ],
            ),
        ));
        let word = Ty::word(span);
        Function {
            span,
            generated: Some(GeneratedReason::Literal),
            name: name.into(),
            args: Vec::new(),
            ret: word.clone(),
            body: vec![
                Stmt {
                    span,
                    kind: StmtKind::Let {
                        binds: DebugBinder::default(),
                        name: pointer.into(),
                        ty: word.clone(),
                    },
                },
                self.assembly_stmt(span, assembly),
                Stmt {
                    span,
                    kind: StmtKind::Return(Expr::var(span, pointer, word)),
                },
            ],
        }
    }

    fn emit_storage_slot_expr(&mut self, expr: &MonoExpr<'db>) -> Expr<'db> {
        match &expr.kind {
            MonoExprKind::StorageIndex {
                storage_kind,
                base,
                index,
            } => {
                let callee = match storage_kind {
                    MonoStorageIndexKind::Mapping => STORAGE_INDEX_SLOT,
                    MonoStorageIndexKind::Array => {
                        self.storage_array_index_used = true;
                        STORAGE_ARRAY_SLOT_HELPER
                    }
                };
                Expr {
                    span: expr.span,
                    ty: Ty::word(expr.span),
                    kind: ExprKind::Call {
                        callee: callee.into(),
                        args: vec![self.emit_storage_slot_expr(base), self.emit_expr(index)],
                    },
                }
            }
            MonoExprKind::TypeAnnot { expr: inner, .. } => self.emit_storage_slot_expr(inner),
            _ => self.emit_expr(expr),
        }
    }

    fn emit_constructor(
        &mut self,
        expr: &MonoExpr<'db>,
        ctor: &MonoId<'db>,
        args: &[MonoExpr<'db>],
    ) -> Expr<'db> {
        let target = if sem_ty_needs_untyped_word_default(self.db, expr.ty.ty()) {
            Ty::word(expr.span)
        } else {
            self.hull_ty(expr.ty.ty(), expr.span)
        };
        let ctor_name = ctor.name.as_str();
        match ctor.builtin_ctor(self.db) {
            Some(MonoBuiltinCtor::Unit) => return Expr::unit(expr.span),
            Some(MonoBuiltinCtor::Pair) => {
                let args = args.iter().map(|arg| self.emit_expr(arg)).collect();
                return product_expr(expr.span, target, args);
            }
            Some(MonoBuiltinCtor::True) => {
                let payload = Expr::unit(expr.span);
                return Expr {
                    span: expr.span,
                    ty: target.clone(),
                    kind: ExprKind::Inr {
                        target,
                        value: Box::new(payload),
                    },
                };
            }
            Some(MonoBuiltinCtor::False) => {
                let payload = Expr::unit(expr.span);
                return Expr {
                    span: expr.span,
                    ty: target.clone(),
                    kind: ExprKind::Inl {
                        target,
                        value: Box::new(payload),
                    },
                };
            }
            Some(MonoBuiltinCtor::Inl | MonoBuiltinCtor::Inr) if args.len() == 1 => {
                let value = self.emit_expr(&args[0]);
                return Expr {
                    span: expr.span,
                    ty: target.clone(),
                    kind: if ctor.is_builtin_ctor(self.db, MonoBuiltinCtor::Inl) {
                        ExprKind::Inl {
                            target,
                            value: Box::new(value),
                        }
                    } else {
                        ExprKind::Inr {
                            target,
                            value: Box::new(value),
                        }
                    },
                };
            }
            _ => {}
        }
        match ctor_name {
            "uint256" | "uint" | "bytes32" | "address" if args.len() == 1 => {
                let mut value = self.emit_expr(&args[0]);
                value.ty = if sem_ty_needs_untyped_word_default(self.db, expr.ty.ty()) {
                    Ty::word(expr.span)
                } else {
                    target
                };
                return value;
            }
            _ => {}
        }

        let Some(layout) = self.adt_layout_for_sem_ty(expr.ty.ty(), expr.span) else {
            self.push(
                expr.span,
                EmitDiagnosticKind::MissingAdtLayout {
                    adt: expr.ty.ty().display(self.db),
                },
            );
            return Expr {
                span: expr.span,
                ty: target,
                kind: ExprKind::Call {
                    callee: ctor_name.into(),
                    args: args.iter().map(|arg| self.emit_expr(arg)).collect(),
                },
            };
        };
        let Some(index) = constructor_index(&layout, ctor_name) else {
            self.push(
                expr.span,
                EmitDiagnosticKind::MissingConstructor {
                    constructor: ctor_name.to_owned(),
                    ty: layout.name,
                },
            );
            return Expr {
                span: expr.span,
                ty: target,
                kind: ExprKind::Call {
                    callee: ctor_name.into(),
                    args: args.iter().map(|arg| self.emit_expr(arg)).collect(),
                },
            };
        };
        let payload_ty = layout.ctors[index].payload.clone();
        let payload_args = args
            .iter()
            .map(|arg| self.emit_expr(arg))
            .collect::<Vec<_>>();
        let payload = product_expr(expr.span, payload_ty, payload_args);
        encode_constructor(expr.span, layout.target, index, layout.ctors.len(), payload)
    }

    fn emit_bin_op(
        &mut self,
        span: Span<'db>,
        ty: Ty<'db>,
        lhs: &MonoExpr<'db>,
        op: BinOp,
        rhs: &MonoExpr<'db>,
    ) -> Expr<'db> {
        match op {
            // EVM shifts take the shift amount first: `shl(shift, value)`.
            BinOp::Shl | BinOp::Shr => {
                return Expr {
                    span,
                    ty,
                    kind: ExprKind::Call {
                        callee: if op == BinOp::Shl { "shl" } else { "shr" }.into(),
                        args: vec![self.emit_expr(rhs), self.emit_expr(lhs)],
                    },
                };
            }
            BinOp::NotEq => {
                let eq = Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Call {
                        callee: "primEqWord".into(),
                        args: vec![self.emit_expr(lhs), self.emit_expr(rhs)],
                    },
                };
                return Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Call {
                        callee: "iszero".into(),
                        args: vec![eq],
                    },
                };
            }
            BinOp::LtEq | BinOp::GtEq => {
                let callee = if matches!(op, BinOp::LtEq) {
                    "gt"
                } else {
                    "lt"
                };
                let cmp = Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Call {
                        callee: callee.into(),
                        args: vec![self.emit_expr(lhs), self.emit_expr(rhs)],
                    },
                };
                return Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Call {
                        callee: "iszero".into(),
                        args: vec![cmp],
                    },
                };
            }
            BinOp::And => {
                return Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::If {
                        target: ty.clone(),
                        cond: Box::new(self.emit_expr(lhs)),
                        then_expr: Box::new(self.emit_expr(rhs)),
                        else_expr: Box::new(bool_expr(span, ty, false)),
                    },
                };
            }
            BinOp::Or => {
                return Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::If {
                        target: ty.clone(),
                        cond: Box::new(self.emit_expr(lhs)),
                        then_expr: Box::new(bool_expr(span, ty.clone(), true)),
                        else_expr: Box::new(self.emit_expr(rhs)),
                    },
                };
            }
            _ => {}
        }
        let Some(callee) = bin_op_name(op) else {
            self.push(
                span,
                EmitDiagnosticKind::UnsupportedMonoConstruct {
                    construct: format!("binary operator {op:?}"),
                },
            );
            return Expr {
                span,
                ty,
                kind: ExprKind::Call {
                    callee: "unsupported".into(),
                    args: Vec::new(),
                },
            };
        };
        Expr {
            span,
            ty,
            kind: ExprKind::Call {
                callee: callee.into(),
                args: vec![self.emit_expr(lhs), self.emit_expr(rhs)],
            },
        }
    }

    fn emit_unary_op(
        &mut self,
        span: Span<'db>,
        ty: Ty<'db>,
        op: UnOp,
        expr: &MonoExpr<'db>,
    ) -> Expr<'db> {
        match op {
            UnOp::Not => {
                let false_expr = Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Inl {
                        target: ty.clone(),
                        value: Box::new(Expr::unit(span)),
                    },
                };
                let true_expr = Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::Inr {
                        target: ty.clone(),
                        value: Box::new(Expr::unit(span)),
                    },
                };
                Expr {
                    span,
                    ty: ty.clone(),
                    kind: ExprKind::If {
                        target: ty,
                        cond: Box::new(self.emit_expr(expr)),
                        then_expr: Box::new(false_expr),
                        else_expr: Box::new(true_expr),
                    },
                }
            }
            UnOp::BitNot => Expr {
                span,
                ty,
                kind: ExprKind::Call {
                    callee: "not".into(),
                    args: vec![self.emit_expr(expr)],
                },
            },
            UnOp::Error => {
                self.push(
                    span,
                    EmitDiagnosticKind::UnsupportedMonoConstruct {
                        construct: "unary error".to_owned(),
                    },
                );
                Expr {
                    span,
                    ty,
                    kind: ExprKind::Call {
                        callee: "unsupported".into(),
                        args: Vec::new(),
                    },
                }
            }
        }
    }

    pub(super) fn fresh_alt(&mut self) -> String {
        let name = format!("$alt{}", self.fresh);
        self.fresh += 1;
        name
    }

    pub(super) fn fresh_temp(&mut self, purpose: &str) -> String {
        let name = format!("${purpose}{}", self.fresh);
        self.fresh += 1;
        name
    }

    pub(super) fn bind_expr(&mut self, name: String, expr: Expr<'db>) {
        self.scopes.last_mut().insert(name, expr);
    }

    pub(super) fn lookup_expr(&self, name: &str) -> Option<Expr<'db>> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).cloned())
    }

    pub(super) fn with_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let predeclared = self.predeclared_lets.len();
        self.scopes.push(BTreeMap::new());
        let out = f(self);
        let _ = self.scopes.pop();
        self.predeclared_lets.truncate(predeclared);
        out
    }

    pub(super) fn push(&mut self, span: Span<'db>, kind: EmitDiagnosticKind) {
        self.diagnostics.push(EmitDiagnostic { span, kind });
    }
}

pub(super) fn expr_reads_var(expr: &Expr<'_>, expected: &str) -> bool {
    match &expr.kind {
        ExprKind::Var(name) => name.as_str() == expected,
        ExprKind::Pair(lhs, rhs) => expr_reads_var(lhs, expected) || expr_reads_var(rhs, expected),
        ExprKind::Fst(expr)
        | ExprKind::Snd(expr)
        | ExprKind::Inl { value: expr, .. }
        | ExprKind::Inr { value: expr, .. }
        | ExprKind::InK { value: expr, .. } => expr_reads_var(expr, expected),
        ExprKind::Call { args, .. } => args.iter().any(|arg| expr_reads_var(arg, expected)),
        ExprKind::If {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_reads_var(cond, expected)
                || expr_reads_var(then_expr, expected)
                || expr_reads_var(else_expr, expected)
        }
        ExprKind::Word(_) | ExprKind::Bool(_) | ExprKind::Unit => false,
    }
}

fn decoded_string_literal(expr: &MonoExpr<'_>) -> Option<Vec<u8>> {
    decoded_string_literal_text(expr).map(String::into_bytes)
}

fn decoded_string_literal_text(expr: &MonoExpr<'_>) -> Option<String> {
    match &expr.kind {
        MonoExprKind::Lit(LitKind::String(source)) => decode_string_literal(source),
        MonoExprKind::TypeAnnot { expr, .. } => decoded_string_literal_text(expr),
        _ => None,
    }
}

fn is_revert_literal_call(expr: &MonoExpr<'_>) -> bool {
    match &expr.kind {
        MonoExprKind::Call { origin, .. } => {
            matches!(origin, MonoCallOrigin::Builtin(MonoIntrinsic::RevertLit))
        }
        MonoExprKind::TypeAnnot { expr, .. } => is_revert_literal_call(expr),
        _ => false,
    }
}

fn revert_literal_call(expr: &MonoExpr<'_>) -> Option<String> {
    match &expr.kind {
        MonoExprKind::Call {
            args,
            origin: MonoCallOrigin::Builtin(MonoIntrinsic::RevertLit),
            ..
        } => {
            let [arg] = args.as_slice() else {
                return None;
            };
            decoded_string_literal_text(arg)
        }
        MonoExprKind::TypeAnnot { expr, .. } => revert_literal_call(expr),
        _ => None,
    }
}

/// Returns the right-padded, big-endian EVM words holding the string bytes and
/// the total allocation size (one length word plus the payload words).
fn string_literal_layout(bytes: &[u8]) -> (Vec<String>, usize) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let words = bytes
        .chunks(32)
        .map(|chunk| {
            let mut word = String::with_capacity(66);
            word.push_str("0x");
            for index in 0..32 {
                let byte = chunk.get(index).copied().unwrap_or(0);
                word.push(HEX[(byte >> 4) as usize] as char);
                word.push(HEX[(byte & 0x0f) as usize] as char);
            }
            word
        })
        .collect::<Vec<_>>();
    let total = 32 * (1 + words.len());
    (words, total)
}

fn call_name(origin: &MonoCallOrigin<'_>, name: &str) -> String {
    match origin {
        MonoCallOrigin::Builtin(intrinsic) => intrinsic_name(*intrinsic).to_owned(),
        MonoCallOrigin::Source(_) | MonoCallOrigin::ByName => name.to_owned(),
    }
}

fn intrinsic_name(intrinsic: MonoIntrinsic) -> &'static str {
    match intrinsic {
        MonoIntrinsic::PrimAddWord => "primAddWord",
        MonoIntrinsic::PrimEqWord => "primEqWord",
        MonoIntrinsic::SubWord => "subWord",
        MonoIntrinsic::MulWord => "mulWord",
        MonoIntrinsic::GtWord => "gtWord",
        MonoIntrinsic::BxorWord => "bxorWord",
        MonoIntrinsic::BandWord => "bandWord",
        MonoIntrinsic::BorWord => "borWord",
        MonoIntrinsic::BnotWord => "bnotWord",
        MonoIntrinsic::WordToInteger => "wordToInteger",
        MonoIntrinsic::WordFromInteger => "wordFromInteger",
        MonoIntrinsic::IntegerAdd => "integerAdd",
        MonoIntrinsic::IntegerSub => "integerSub",
        MonoIntrinsic::IntegerMul => "integerMul",
        MonoIntrinsic::IntegerLt => "integerLt",
        MonoIntrinsic::IntegerEq => "integerEq",
        MonoIntrinsic::ConcatLit => "concatLit",
        MonoIntrinsic::StrlenLit => "strlenLit",
        MonoIntrinsic::KeccakLit => "keccakLit",
        MonoIntrinsic::KeccakWordLit => "keccakWordLit",
        MonoIntrinsic::MemStringFromLit => "memStringFromLit",
        MonoIntrinsic::RevertLit => "revertLit",
    }
}

fn bin_op_name(op: BinOp) -> Option<&'static str> {
    match op {
        // Primitive words already wrap, so an unchecked operator lowers alike.
        BinOp::Add | BinOp::UncheckedAdd => Some("add"),
        BinOp::Sub | BinOp::UncheckedSub => Some("sub"),
        BinOp::Mul | BinOp::UncheckedMul => Some("mul"),
        BinOp::Div | BinOp::UncheckedDiv => Some("div"),
        BinOp::Mod | BinOp::UncheckedMod => Some("mod"),
        BinOp::BitAnd => Some("and"),
        BinOp::BitXor => Some("xor"),
        BinOp::BitOr => Some("or"),
        BinOp::Eq => Some("primEqWord"),
        BinOp::Lt => Some("lt"),
        BinOp::Gt => Some("gt"),
        // Emitted with swapped arguments by `emit_bin_op`.
        BinOp::Shl | BinOp::Shr => None,
        BinOp::NotEq | BinOp::LtEq | BinOp::GtEq | BinOp::And | BinOp::Or | BinOp::Error => None,
    }
}

fn mono_expr_name(kind: &MonoExprKind<'_>) -> &'static str {
    match kind {
        MonoExprKind::Field { .. } => "field access",
        MonoExprKind::Index { .. } => "index access",
        MonoExprKind::StorageIndex { .. } => "storage index access",
        MonoExprKind::Match { .. } => "expression match",
        MonoExprKind::Proxy(_) => "proxy expression",
        MonoExprKind::Lambda { .. } => "lambda expression",
        MonoExprKind::ClosureDispatch { .. } => "closure dispatch",
        MonoExprKind::Error => "error expression",
        _ => "expression",
    }
}

fn sem_ty_is_storage_ref<'db>(db: &'db dyn hir_ty::Db, ty: SemTy<'db>) -> bool {
    matches!(
        ty.kind(db),
        SemTyKind::Named {
            ctor: TyCtor::User(storage),
            args,
        } if args.len() == 1 && is_canonical_std_def_named(db, storage.def, "storage")
    )
}

fn bool_match_expr_arms<'a, 'db>(
    db: &'db dyn hir_ty::Db,
    arms: &'a [MonoExprArm<'db>],
) -> Option<(&'a MonoExpr<'db>, &'a MonoExpr<'db>)> {
    let mut then_expr = None;
    let mut else_expr = None;
    for arm in arms {
        match bool_constructor_pat_value(db, &arm.pat)? {
            true if then_expr.is_none() => then_expr = Some(&arm.expr),
            false if else_expr.is_none() => else_expr = Some(&arm.expr),
            _ => return None,
        }
    }
    Some((then_expr?, else_expr?))
}

fn bool_constructor_pat_value<'db>(db: &'db dyn hir_ty::Db, pat: &MonoPat<'db>) -> Option<bool> {
    match &pat.kind {
        MonoPatKind::Con { ctor, args }
            if args.is_empty() && ctor.is_builtin_ctor(db, MonoBuiltinCtor::True) =>
        {
            Some(true)
        }
        MonoPatKind::Con { ctor, args }
            if args.is_empty() && ctor.is_builtin_ctor(db, MonoBuiltinCtor::False) =>
        {
            Some(false)
        }
        _ => None,
    }
}

#[cfg(test)]
mod string_literal_tests {
    use super::{decode_string_literal, string_literal_layout};

    #[test]
    fn layout_uses_utf8_bytes_and_word_boundaries() {
        assert_eq!(string_literal_layout(b""), (Vec::new(), 32));

        let (words, total) = string_literal_layout("é".as_bytes());
        assert_eq!(total, 64);
        assert_eq!(words.len(), 1);
        assert_eq!(words[0].len(), 66);
        assert!(words[0].starts_with("0xc3a9"), "{}", words[0]);
        assert!(words[0].ends_with(&"0".repeat(60)), "{}", words[0]);

        let (words, total) = string_literal_layout(&[b'a'; 32]);
        assert_eq!(words, vec![format!("0x{}", "61".repeat(32))]);
        assert_eq!(total, 64);

        let mut bytes = vec![b'a'; 32];
        bytes.push(b'b');
        let (words, total) = string_literal_layout(&bytes);
        assert_eq!(words.len(), 2);
        assert_eq!(words[0], format!("0x{}", "61".repeat(32)));
        assert_eq!(words[1], format!("0x62{}", "00".repeat(31)));
        assert_eq!(total, 96);
    }

    #[test]
    fn source_escapes_are_decoded_before_materialization() {
        assert_eq!(
            decode_string_literal(r#""a\n\t\"\\b""#),
            Some("a\n\t\"\\b".to_owned())
        );
        assert_eq!(decode_string_literal(r#""before\qafter""#), None);
        assert_eq!(decode_string_literal("not quoted"), None);
    }
}
