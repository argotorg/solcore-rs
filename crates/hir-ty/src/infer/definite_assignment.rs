//! Definite assignment on the inferred, unspecialized source body.
use super::*;
use hir::{ast::Ident, span::SpannedElem};

type Local<'db> = (FuncBody<'db>, Id<Stmt<'db>>);

fn let_binding<'db>(resolution: &hir_nameres::Resolution<'db>) -> Option<Local<'db>> {
    match resolution {
        hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt }) => {
            Some((*body, *stmt))
        }
        _ => None,
    }
}

// The union of possibly unassigned locals is the intersection rule for definite
// assignment. None means there is no fallthrough path. Continue targets the
// nearest loop, which consumes it when deciding whether its post is reachable.
#[derive(Clone, Default)]
struct Flow<'db> {
    next: Option<FxHashSet<Id<Stmt<'db>>>>,
    continued: bool,
}

impl<'db> Flow<'db> {
    fn entry() -> Self {
        Self {
            next: Some(FxHashSet::default()),
            continued: false,
        }
    }

    fn join(&mut self, other: Self) {
        if let Some(locals) = other.next {
            self.next
                .get_or_insert_with(FxHashSet::default)
                .extend(locals);
        }
        self.continued |= other.continued;
    }

    fn loop_body(&self) -> Self {
        Self {
            next: self.next.clone(),
            continued: false,
        }
    }

    fn loop_post(&self, body: &Self) -> Self {
        if body.next.is_some() || body.continued {
            self.loop_body()
        } else {
            Self::default()
        }
    }

    fn continue_loop(&mut self) {
        self.continued |= self.next.take().is_some();
    }
}

impl<'db> InferCtx<'db> {
    pub(super) fn check_definite_assignment(&mut self) {
        if !self.let_tys.keys().any(|(body, stmt)| {
            matches!(
                body.stmts(self.db)[*stmt].kind,
                StmtKind::Let { init: None, .. }
            )
        }) {
            return;
        }
        let assembly = self
            .assembly_resolutions
            .iter()
            .filter_map(|occurrence| {
                Some((occurrence.reference(), let_binding(&occurrence.resolution)?))
            })
            .collect();
        let body = self.root_body;
        let stmts = body.top_level_stmts(self.db);
        let mut check = BodyCheck {
            ctx: self,
            body,
            assembly: &assembly,
            captures: Vec::new(),
        };
        check.stmts(stmts, &mut Flow::entry());
    }

    fn singleton_type(&mut self, ty: InferTy<'db>) -> bool {
        match ty {
            InferTy::Named { ctor: TyCtor::Builtin(BuiltinTyCtor::Unit), args } => args.is_empty(),
            InferTy::Tuple(elems) => elems.is_empty(),
            InferTy::Named {
                ctor: TyCtor::User(UserTyCtor { kind: UserTyCtorKind::Adt, def }),
                ..
            } => self.lookup_adt_info(def).is_some_and(
                |info| matches!(info.adt.ctors(self.db).as_slice(), [ctor] if ctor.field_count == 0),
            ),
            _ => false,
        }
    }
}

struct BodyCheck<'a, 'db> {
    ctx: &'a mut InferCtx<'db>,
    body: FuncBody<'db>,
    assembly: &'a FxHashMap<SpannedElem<'db, Ident<'db>>, Local<'db>>,
    // A closure captures every free local it mentions, including write targets
    // and mentions in dead code or in a nested closure.
    captures: Vec<Local<'db>>,
}

impl<'db> BodyCheck<'_, 'db> {
    fn local_expr(&self, expr: Id<Expr<'db>>) -> Option<Local<'db>> {
        self.ctx
            .expr_resolutions
            .get(&(self.body, expr))
            .and_then(let_binding)
    }

    fn own_or_capture(&mut self, local: Option<Local<'db>>) -> Option<Id<Stmt<'db>>> {
        let (body, stmt) = local?;
        if body == self.body {
            return Some(stmt);
        }
        if !self.captures.contains(&(body, stmt)) {
            self.captures.push((body, stmt));
        }
        None
    }

    fn read(&mut self, local: Option<Local<'db>>, span: Span<'db>, flow: &Flow<'db>) {
        if let Some(stmt) = self.own_or_capture(local)
            && flow
                .next
                .as_ref()
                .is_some_and(|locals| locals.contains(&stmt))
            && let StmtKind::Let { name, .. } = &self.body.stmts(self.ctx.db)[stmt].kind
        {
            self.ctx
                .diagnostics
                .push(TypeckDiagnostic::UnassignedLocal {
                    span: self.ctx.label_span(span),
                    declaration: self.ctx.label_span(name.span(self.ctx.db)),
                    name: ident_text(self.ctx.db, name),
                });
        }
    }

    fn assign(&mut self, local: Option<Local<'db>>, flow: &mut Flow<'db>) {
        if let Some(stmt) = self.own_or_capture(local)
            && let Some(locals) = &mut flow.next
        {
            locals.remove(&stmt);
        }
    }

    fn stmts(&mut self, stmts: &[Id<Stmt<'db>>], flow: &mut Flow<'db>) {
        let db = self.ctx.db;
        for &stmt in stmts {
            match &self.body.stmts(db)[stmt].kind {
                StmtKind::Let {
                    init: Some(expr), ..
                }
                | StmtKind::Expr(expr) => self.expr(*expr, flow),
                StmtKind::Let {
                    init: None,
                    ty,
                    comptime,
                    name,
                } => {
                    let inferred = self.ctx.let_ty(self.body, stmt);
                    let inferred = self.ctx.engine.resolve(inferred);
                    let inferred = self.ctx.normalize_aliases(inferred);
                    if comptime.is_some()
                        || ty.is_some() && matches!(inferred, InferTy::Comptime(_))
                    {
                        self.ctx
                            .diagnostics
                            .push(TypeckDiagnostic::MissingComptimeInitializer {
                                span: self.ctx.stmt_label_span(self.body, stmt),
                                name: ident_text(db, name),
                            });
                    } else if let Some(locals) = &mut flow.next
                        && !self.ctx.singleton_type(inferred)
                    {
                        locals.insert(stmt);
                    }
                }
                StmtKind::Assign { op, lhs, rhs, .. } => {
                    let bare_name = matches!(self.body.exprs(db)[*lhs].kind, ExprKind::Ident(_));
                    if !bare_name || *op != AssignOp::Plain {
                        self.expr(*lhs, flow);
                    }
                    self.expr(*rhs, flow);
                    if bare_name {
                        self.assign(self.local_expr(*lhs), flow);
                    }
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(*cond, flow);
                    let mut yes = flow.clone();
                    self.stmts(then_body, &mut yes);
                    if let Some(no) = else_body {
                        self.stmts(no, flow);
                    }
                    flow.join(yes);
                }
                StmtKind::Match { scrutinees, arms } => {
                    for &expr in scrutinees {
                        self.expr(expr, flow);
                    }
                    let mut exits = Flow {
                        next: None,
                        continued: flow.continued,
                    };
                    for arm in arms {
                        let mut branch = flow.clone();
                        for &pat in &arm.pats {
                            self.pat(pat, &branch);
                        }
                        self.stmts(&arm.body, &mut branch);
                        exits.join(branch);
                    }
                    *flow = exits;
                }
                StmtKind::For {
                    init,
                    cond,
                    post,
                    body,
                } => {
                    self.stmts(init, flow);
                    self.expr(*cond, flow);
                    let mut iteration = flow.loop_body();
                    self.stmts(body, &mut iteration);
                    self.stmts(post, &mut flow.loop_post(&iteration));
                }
                StmtKind::Block { body } => self.stmts(body, flow),
                StmtKind::Assembly { body } => self.yul_stmts(body, flow),
                StmtKind::Return(value) => {
                    if let Some(expr) = value {
                        self.expr(*expr, flow);
                    }
                    flow.next = None;
                }
                StmtKind::Break => flow.next = None,
                StmtKind::Continue => flow.continue_loop(),
                StmtKind::Error => {}
            }
        }
    }

    fn pat(&mut self, pat: Id<Pat<'db>>, flow: &Flow<'db>) {
        match &self.body.pats(self.ctx.db)[pat].kind {
            PatKind::ComptimeLabel { expr, .. } => self.expr(*expr, flow),
            PatKind::Ctor { args, .. } | PatKind::Tuple { elems: args } => {
                for &arg in args {
                    self.pat(arg, flow);
                }
            }
            PatKind::Wildcard | PatKind::Var(_) | PatKind::Lit(_) | PatKind::Error => {}
        }
    }

    // Source expressions cannot assign an enclosing local. In particular a
    // short-circuit RHS and each arm of a conditional see the input state.
    fn expr(&mut self, id: Id<Expr<'db>>, flow: &Flow<'db>) {
        let db = self.ctx.db;
        let expr = &self.body.exprs(db)[id];
        match &expr.kind {
            ExprKind::Ident(name) => self.read(self.local_expr(id), name.span(db), flow),
            ExprKind::Lambda { body, .. } => {
                let mut nested = BodyCheck {
                    ctx: self.ctx,
                    body: *body,
                    assembly: self.assembly,
                    captures: Vec::new(),
                };
                let mut entry = Flow {
                    next: flow.next.as_ref().map(|_| FxHashSet::default()),
                    continued: false,
                };
                nested.stmts(body.top_level_stmts(db), &mut entry);
                for local in nested.captures {
                    self.read(Some(local), expr.span, flow);
                }
            }
            ExprKind::BinOp { lhs, rhs, .. }
            | ExprKind::Index {
                base: lhs,
                index: rhs,
            } => {
                self.expr(*lhs, flow);
                self.expr(*rhs, flow);
            }
            ExprKind::Slice { base, start, end } => {
                self.expr(*base, flow);
                for &bound in start.iter().chain(end) {
                    self.expr(bound, flow);
                }
            }
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr(*cond, flow);
                self.expr(*then_expr, flow);
                self.expr(*else_expr, flow);
            }
            ExprKind::Call { callee, args } => {
                self.expr(*callee, flow);
                for &arg in args {
                    self.expr(arg, flow);
                }
            }
            ExprKind::DotCtor { args, .. } | ExprKind::Tuple(args) | ExprKind::Array(args) => {
                for &arg in args {
                    self.expr(arg, flow);
                }
            }
            ExprKind::NewArray { len: expr, .. }
            | ExprKind::Field { base: expr, .. }
            | ExprKind::TypeAnnot { expr, .. }
            | ExprKind::UnaryOp { expr, .. } => self.expr(*expr, flow),
            ExprKind::Lit(_) | ExprKind::Proxy { .. } | ExprKind::Error => {}
        }
    }

    fn yul_expr(&mut self, expr: &YulExpr<'db>, flow: &Flow<'db>) {
        match &expr.kind {
            YulExprKind::Ident(name) => {
                let span = name.span(self.ctx.db);
                self.read(self.assembly.get(name).copied(), span, flow);
            }
            YulExprKind::Call { args, .. } => {
                for arg in args {
                    self.yul_expr(arg, flow);
                }
            }
            YulExprKind::Lit(_) | YulExprKind::Error => {}
        }
    }

    fn yul_stmts(&mut self, stmts: &[YulStmt<'db>], flow: &mut Flow<'db>) {
        for stmt in stmts {
            match &stmt.kind {
                YulStmtKind::Block(body) => self.yul_stmts(body, flow),
                YulStmtKind::Let { init, .. } => {
                    if let Some(expr) = init {
                        self.yul_expr(expr, flow);
                    }
                }
                YulStmtKind::Assign { names, value } => {
                    self.yul_expr(value, flow);
                    for name in names {
                        self.assign(self.assembly.get(name).copied(), flow);
                    }
                }
                YulStmtKind::Expr(expr) => {
                    self.yul_expr(expr, flow);
                    if self.ctx.yul_call_halts(expr) {
                        flow.next = None;
                    }
                }
                YulStmtKind::If { cond, body } => {
                    self.yul_expr(cond, flow);
                    let mut branch = flow.clone();
                    self.yul_stmts(body, &mut branch);
                    flow.join(branch);
                }
                YulStmtKind::Switch {
                    expr,
                    cases,
                    default,
                } => {
                    self.yul_expr(expr, flow);
                    let mut exits = flow.clone();
                    if default.is_some() {
                        exits.next = None;
                    }
                    for branch in cases.iter().map(|case| &case.body).chain(default) {
                        let mut arm = flow.clone();
                        self.yul_stmts(branch, &mut arm);
                        exits.join(arm);
                    }
                    *flow = exits;
                }
                YulStmtKind::For {
                    init,
                    cond,
                    post,
                    body,
                } => {
                    self.yul_stmts(init, flow);
                    self.yul_expr(cond, flow);
                    let mut iteration = flow.loop_body();
                    self.yul_stmts(body, &mut iteration);
                    self.yul_stmts(post, &mut flow.loop_post(&iteration));
                }
                YulStmtKind::Continue => flow.continue_loop(),
                YulStmtKind::Break => flow.next = None,
                // A valid leave is inside a Yul function, which cannot capture source locals.
                YulStmtKind::FunctionDef { .. } | YulStmtKind::Leave | YulStmtKind::Error => {}
            }
        }
    }
}
