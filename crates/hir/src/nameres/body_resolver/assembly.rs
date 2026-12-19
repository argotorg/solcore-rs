use super::*;
use crate::ast::function::{YulExpr, YulExprKind, YulStmt, YulStmtKind};

#[derive(Clone, Default)]
struct AssemblyScope<'db> {
    variables: FxHashMap<Ident<'db>, Span<'db>>,
    functions: FxHashMap<Ident<'db>, Span<'db>>,
    in_function: bool,
}

type NameConflicts<'db> = FxHashMap<SpannedElem<'db, Ident<'db>>, Vec<Span<'db>>>;

impl<'db> BodyResolver<'db, '_> {
    pub(super) fn assembly(&mut self, body: &[YulStmt<'db>]) {
        let mut conflicts = NameConflicts::default();
        self.assembly_sequence(body, &mut AssemblyScope::default(), &mut conflicts);
        // A hoisted function may conflict with several earlier variables. Point
        // to the function once and retain each conflicting declaration.
        let mut conflicts: Vec<_> = conflicts.into_iter().collect();
        conflicts.sort_by_key(|(later, _)| later.span(self.db).begin());
        for (later, earlier) in conflicts {
            self.map
                .diagnostics
                .push(NameresDiagnostic::YulVariableFunction {
                    name: ident_text(self.db, &later),
                    span: LabelSpan::from_span(self.db, later.span(self.db)),
                    earlier: earlier
                        .into_iter()
                        .map(|s| LabelSpan::from_span(self.db, s))
                        .collect(),
                });
        }
    }

    fn assembly_sequence(
        &mut self,
        body: &[YulStmt<'db>],
        scope: &mut AssemblyScope<'db>,
        conflicts: &mut NameConflicts<'db>,
    ) {
        // Functions are visible throughout this block. Check inherited variables now
        // and variables introduced in this block at their individual declarations.
        for stmt in body {
            if let YulStmtKind::FunctionDef { name, .. } = &stmt.kind {
                let ident = *name.atom();
                let previous = scope.variables.get(&ident).copied().or_else(|| {
                    if scope.in_function {
                        return None;
                    }
                    self.local_binding(ident.text(self.db))
                        .map(|(_, span)| *span)
                });
                if let Some(previous) = previous {
                    conflicts.entry(*name).or_default().push(previous);
                }
                scope.functions.insert(ident, name.span(self.db));
            }
        }
        for stmt in body {
            match &stmt.kind {
                YulStmtKind::Let { names, init } => {
                    if let Some(init) = init {
                        self.assembly_expr(init, scope);
                    }
                    diagnostic::check_list_names(
                        self.db,
                        names.iter(),
                        "Yul let",
                        &mut self.map.diagnostics,
                    );
                    for name in names {
                        self.assembly_variable(name, scope, conflicts);
                    }
                }
                YulStmtKind::Assign { names, value } => {
                    diagnostic::check_list_names(
                        self.db,
                        names.iter(),
                        "Yul assignment",
                        &mut self.map.diagnostics,
                    );
                    for name in names {
                        self.assembly_name(name, scope);
                    }
                    self.assembly_expr(value, scope);
                }
                YulStmtKind::Expr(expr) => self.assembly_expr(expr, scope),
                YulStmtKind::Block(body) => {
                    self.assembly_sequence(body, &mut scope.clone(), conflicts)
                }
                YulStmtKind::If { cond, body } => {
                    self.assembly_expr(cond, scope);
                    self.assembly_sequence(body, &mut scope.clone(), conflicts);
                }
                YulStmtKind::For {
                    init,
                    cond,
                    post,
                    body,
                } => {
                    let mut inner = scope.clone();
                    self.assembly_sequence(init, &mut inner, conflicts);
                    self.assembly_expr(cond, &inner);
                    self.assembly_sequence(body, &mut inner.clone(), conflicts);
                    self.assembly_sequence(post, &mut inner, conflicts);
                }
                YulStmtKind::Switch {
                    expr,
                    cases,
                    default,
                } => {
                    self.assembly_expr(expr, scope);
                    for case in cases {
                        self.assembly_sequence(&case.body, &mut scope.clone(), conflicts);
                    }
                    if let Some(body) = default {
                        self.assembly_sequence(body, &mut scope.clone(), conflicts);
                    }
                }
                YulStmtKind::FunctionDef {
                    params, rets, body, ..
                } => {
                    let mut inner = AssemblyScope {
                        functions: scope.functions.clone(),
                        in_function: true,
                        ..AssemblyScope::default()
                    };
                    diagnostic::check_list_names(
                        self.db,
                        params.iter().chain(rets),
                        "Yul function parameters and results",
                        &mut self.map.diagnostics,
                    );
                    for name in params.iter().chain(rets) {
                        self.assembly_variable(name, &mut inner, conflicts);
                    }
                    self.assembly_sequence(body, &mut inner, conflicts);
                }
                YulStmtKind::Leave
                | YulStmtKind::Break
                | YulStmtKind::Continue
                | YulStmtKind::Error => {}
            }
        }
    }

    fn assembly_variable(
        &self,
        name: &SpannedElem<'db, Ident<'db>>,
        scope: &mut AssemblyScope<'db>,
        conflicts: &mut NameConflicts<'db>,
    ) {
        let ident = *name.atom();
        let variable = name.span(self.db);
        if let Some(&function) = scope.functions.get(&ident) {
            // The two Yul declarations belong to the same source assembly.
            // Hoisting can put a later function in scope at an earlier let.
            let (first, later) = if function.begin() <= variable.begin() {
                (function, variable)
            } else {
                (variable, function)
            };
            conflicts
                .entry(SpannedElem::new(ident, later))
                .or_default()
                .push(first);
        }
        scope.variables.insert(ident, variable);
    }

    fn assembly_expr(&mut self, expr: &YulExpr<'db>, scope: &AssemblyScope<'db>) {
        match &expr.kind {
            YulExprKind::Ident(name) => self.assembly_name(name, scope),
            YulExprKind::Call { args, .. } => {
                for arg in args {
                    self.assembly_expr(arg, scope);
                }
            }
            YulExprKind::Lit(_) | YulExprKind::Error => {}
        }
    }

    fn assembly_name(&mut self, name: &SpannedElem<'db, Ident<'db>>, scope: &AssemblyScope<'db>) {
        if !scope.in_function
            && !scope.variables.contains_key(name.atom())
            && let Some(resolution) = self.lookup_local(ident_text_str(self.db, name))
        {
            self.map.assembly.push(BodyAssemblyResolution {
                name: *name.atom(),
                span: name.span(self.db),
                resolution,
            });
        }
    }
}
