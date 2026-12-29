use std::cell::RefCell;

use hir_ty::Db;
use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    assigned::AssignedNames,
    known::{collect_pat_binders, lvalue_root_name},
    yul_const::{asm_is_comptime_pure, asm_is_interpretable},
};
use crate::ir::{
    MonoCallOrigin, MonoExpr, MonoExprKind, MonoFunction, MonoIntrinsic, MonoItem, MonoModule,
    MonoParam, MonoStmt, MonoStmtKind,
    visit::{Visitor, walk_expr},
};

pub(super) fn compute_pure_funs<'db>(
    db: &'db dyn Db,
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
) -> FxHashSet<String> {
    compute_pure_funs_with(db, functions, storage_fields, PurityMode::Evaluation)
}

/// Functions the evaluator may unfold. This is `compute_pure_funs` widened by
/// one rule: an expression statement may call an effectful function (for
/// example a reverting `panic(0x11)` guard) when its arguments are pure.
/// Unfolding such a function is sound only because `eval_fun_body` aborts as
/// soon as an effectful residual survives evaluation, so checked arithmetic
/// still folds whenever its guards are statically false.
pub(super) fn compute_inlinable_funs<'db>(
    db: &'db dyn Db,
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
) -> FxHashSet<String> {
    compute_pure_funs_with(db, functions, storage_fields, PurityMode::Inlining)
}

/// Structural comptime classification cannot assume the evaluator's memory
/// state. Memory operations may fold during evaluation, but an unevaluated
/// memory read or write is never evidence that a call is comptime.
pub(super) fn compute_comptime_pure_funs<'db>(
    db: &'db dyn Db,
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
) -> FxHashSet<String> {
    compute_pure_funs_with(db, functions, storage_fields, PurityMode::Comptime)
}

/// `compute_comptime_pure_funs` widened like `compute_inlinable_funs`: a
/// comptime call to one of these folds unless a guarded effect is reached, in
/// which case the call site reports that it could not be evaluated.
pub(super) fn compute_comptime_inlinable_funs<'db>(
    db: &'db dyn Db,
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
) -> FxHashSet<String> {
    compute_pure_funs_with(db, functions, storage_fields, PurityMode::ComptimeInlining)
}

#[derive(Clone, Copy)]
enum PurityMode {
    Evaluation,
    Inlining,
    Comptime,
    ComptimeInlining,
}

fn compute_pure_funs_with<'db>(
    db: &'db dyn Db,
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
    mode: PurityMode,
) -> FxHashSet<String> {
    let mut pure = FxHashSet::default();
    loop {
        let before = pure.len();
        for (name, function) in functions {
            if pure.contains(name) || name == "revertLit" {
                continue;
            }
            if function_is_pure_with(db, function, &pure, name, storage_fields, mode) {
                pure.insert(name.clone());
            }
        }
        if pure.len() == before {
            return pure;
        }
    }
}

pub(super) fn intrinsic_is_pure(intrinsic: MonoIntrinsic) -> bool {
    match intrinsic {
        MonoIntrinsic::PrimAddWord
        | MonoIntrinsic::PrimEqWord
        | MonoIntrinsic::SubWord
        | MonoIntrinsic::MulWord
        | MonoIntrinsic::GtWord
        | MonoIntrinsic::BxorWord
        | MonoIntrinsic::BandWord
        | MonoIntrinsic::BorWord
        | MonoIntrinsic::BnotWord
        | MonoIntrinsic::WordToInteger
        | MonoIntrinsic::WordFromInteger
        | MonoIntrinsic::IntegerAdd
        | MonoIntrinsic::IntegerSub
        | MonoIntrinsic::IntegerMul
        | MonoIntrinsic::IntegerLt
        | MonoIntrinsic::IntegerEq
        | MonoIntrinsic::ConcatLit
        | MonoIntrinsic::StrlenLit
        | MonoIntrinsic::KeccakLit
        | MonoIntrinsic::KeccakWordLit => true,
        // Materialization mutates EVM memory; revertLit terminates execution.
        MonoIntrinsic::MemStringFromLit | MonoIntrinsic::RevertLit => false,
    }
}

pub(super) fn function_is_pure<'db>(
    db: &'db dyn Db,
    function: &MonoFunction<'db>,
    pure: &FxHashSet<String>,
    self_name: &str,
    storage_fields: &FxHashSet<String>,
) -> bool {
    function_is_pure_with(
        db,
        function,
        pure,
        self_name,
        storage_fields,
        PurityMode::Evaluation,
    )
}

pub(super) fn function_is_inlinable<'db>(
    db: &'db dyn Db,
    function: &MonoFunction<'db>,
    inlinable: &FxHashSet<String>,
    self_name: &str,
    storage_fields: &FxHashSet<String>,
) -> bool {
    function_is_pure_with(
        db,
        function,
        inlinable,
        self_name,
        storage_fields,
        PurityMode::Inlining,
    )
}

pub(super) fn function_is_comptime_inlinable<'db>(
    db: &'db dyn Db,
    function: &MonoFunction<'db>,
    inlinable: &FxHashSet<String>,
    self_name: &str,
    storage_fields: &FxHashSet<String>,
) -> bool {
    function_is_pure_with(
        db,
        function,
        inlinable,
        self_name,
        storage_fields,
        PurityMode::ComptimeInlining,
    )
}

pub(super) fn function_is_comptime_pure<'db>(
    db: &'db dyn Db,
    function: &MonoFunction<'db>,
    pure: &FxHashSet<String>,
    self_name: &str,
    storage_fields: &FxHashSet<String>,
) -> bool {
    function_is_pure_with(
        db,
        function,
        pure,
        self_name,
        storage_fields,
        PurityMode::Comptime,
    )
}

fn function_is_pure_with<'db>(
    db: &'db dyn Db,
    function: &MonoFunction<'db>,
    pure: &FxHashSet<String>,
    self_name: &str,
    storage_fields: &FxHashSet<String>,
    mode: PurityMode,
) -> bool {
    let mut locals = function
        .params
        .iter()
        .map(|param| param.name.clone())
        .collect::<FxHashSet<_>>();
    let mut assigned = FxHashSet::default();
    collect_assigned_locals(&function.body, &mut assigned);
    PurityChecker {
        db,
        pure,
        self_name,
        storage_fields,
        mode,
        pure_lambdas: RefCell::new(FxHashSet::default()),
        assigned,
    }
    .stmts(&function.body, &mut locals)
}

/// The locals assigned anywhere in `stmts`.
fn collect_assigned_locals(stmts: &[MonoStmt<'_>], out: &mut FxHashSet<String>) {
    for stmt in stmts {
        match &stmt.kind {
            MonoStmtKind::Assign { lhs, .. } => {
                if let MonoExprKind::Var(id) = &lhs.kind {
                    out.insert(id.name.clone());
                }
            }
            MonoStmtKind::Match { arms, .. } => {
                for arm in arms {
                    collect_assigned_locals(&arm.body, out);
                }
            }
            MonoStmtKind::For {
                init, post, body, ..
            } => {
                collect_assigned_locals(init, out);
                collect_assigned_locals(post, out);
                collect_assigned_locals(body, out);
            }
            MonoStmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_locals(then_body, out);
                if let Some(body) = else_body {
                    collect_assigned_locals(body, out);
                }
            }
            MonoStmtKind::Block(body) => collect_assigned_locals(body, out),
            MonoStmtKind::Let { .. }
            | MonoStmtKind::Return(_)
            | MonoStmtKind::Expr(_)
            | MonoStmtKind::Assembly(_)
            | MonoStmtKind::Break
            | MonoStmtKind::Continue
            | MonoStmtKind::Error => {}
        }
    }
}

/// The parameters and body of a lambda expression, through annotations.
fn lambda_parts<'a, 'db>(
    expr: &'a MonoExpr<'db>,
) -> Option<(&'a [MonoParam<'db>], &'a [MonoStmt<'db>])> {
    match &expr.kind {
        MonoExprKind::Lambda { params, body, .. } => Some((params, body)),
        MonoExprKind::TypeAnnot { expr, .. } => lambda_parts(expr),
        _ => None,
    }
}

struct PurityChecker<'a, 'db> {
    db: &'db dyn Db,
    pure: &'a FxHashSet<String>,
    self_name: &'a str,
    storage_fields: &'a FxHashSet<String>,
    mode: PurityMode,
    /// Locals bound to a lambda whose body is pure in this mode and never
    /// assigned again: a call of one is as pure as its arguments.
    pure_lambdas: RefCell<FxHashSet<String>>,
    assigned: FxHashSet<String>,
}

impl<'db> PurityChecker<'_, 'db> {
    fn stmts(&self, stmts: &[MonoStmt<'db>], locals: &mut FxHashSet<String>) -> bool {
        for stmt in stmts {
            if !self.stmt(stmt, locals) {
                return false;
            }
        }
        true
    }

    fn stmt(&self, stmt: &MonoStmt<'db>, locals: &mut FxHashSet<String>) -> bool {
        match &stmt.kind {
            MonoStmtKind::Let { id, init, .. } => {
                if !init.as_ref().is_none_or(|expr| self.expr(expr)) {
                    return false;
                }
                let pure_lambda = !self.assigned.contains(&id.name)
                    && init
                        .as_ref()
                        .and_then(lambda_parts)
                        .is_some_and(|(params, body)| {
                            let mut lambda_locals = locals.clone();
                            lambda_locals.extend(params.iter().map(|param| param.name.clone()));
                            self.stmts(body, &mut lambda_locals)
                        });
                if pure_lambda {
                    self.pure_lambdas.borrow_mut().insert(id.name.clone());
                } else {
                    self.pure_lambdas.borrow_mut().remove(&id.name);
                }
                locals.insert(id.name.clone());
                true
            }
            MonoStmtKind::Return(expr) => expr.as_ref().is_none_or(|expr| self.expr(expr)),
            MonoStmtKind::Expr(MonoExpr {
                kind: MonoExprKind::Call { args, .. },
                ..
            }) if matches!(
                self.mode,
                PurityMode::Inlining | PurityMode::ComptimeInlining
            ) =>
            {
                args.iter().all(|arg| self.expr(arg))
            }
            MonoStmtKind::Expr(expr) => self.expr(expr),
            MonoStmtKind::Assign { lhs, rhs, .. } => {
                !lvalue_writes_storage(lhs, self.storage_fields, locals)
                    && self.expr(lhs)
                    && self.expr(rhs)
            }
            MonoStmtKind::Match { scrutinees, arms } => {
                scrutinees.iter().all(|expr| self.expr(expr))
                    && arms.iter().all(|arm| {
                        let mut arm_locals = locals.clone();
                        for pat in &arm.pats {
                            collect_pat_binders(pat, &mut arm_locals);
                        }
                        arm.guard.as_ref().is_none_or(|guard| self.expr(guard))
                            && self.stmts(&arm.body, &mut arm_locals)
                    })
            }
            MonoStmtKind::For {
                init,
                cond,
                post,
                body,
            } => {
                let mut loop_locals = locals.clone();
                let mut post_locals = loop_locals.clone();
                self.stmts(init, &mut loop_locals)
                    && self.expr(cond)
                    && self.stmts(post, &mut post_locals)
                    && self.stmts(body, &mut loop_locals)
            }
            MonoStmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let mut then_locals = locals.clone();
                let mut else_locals = locals.clone();
                self.expr(cond)
                    && self.stmts(then_body, &mut then_locals)
                    && else_body
                        .as_ref()
                        .is_none_or(|body| self.stmts(body, &mut else_locals))
            }
            MonoStmtKind::Block(body) => {
                let mut block_locals = locals.clone();
                self.stmts(body, &mut block_locals)
            }
            MonoStmtKind::Assembly(body) => match self.mode {
                PurityMode::Evaluation | PurityMode::Inlining => {
                    asm_is_interpretable(self.db, body)
                }
                PurityMode::Comptime | PurityMode::ComptimeInlining => {
                    asm_is_comptime_pure(self.db, body)
                }
            },
            MonoStmtKind::Break | MonoStmtKind::Continue => true,
            MonoStmtKind::Error => false,
        }
    }

    fn expr(&self, expr: &MonoExpr<'db>) -> bool {
        let pure_lambdas = self.pure_lambdas.borrow();
        let mut visitor = ExprPurityVisitor {
            pure: self.pure,
            self_name: Some(self.self_name),
            is_pure: true,
            pure_lambdas: Some(&pure_lambdas),
        };
        visitor.visit_expr(expr);
        visitor.is_pure
    }
}

pub(super) fn expr_is_pure(expr: &MonoExpr<'_>, pure: &FxHashSet<String>) -> bool {
    expr_is_pure_with_self(expr, pure, None)
}

fn expr_is_pure_with_self(
    expr: &MonoExpr<'_>,
    pure: &FxHashSet<String>,
    self_name: Option<&str>,
) -> bool {
    let mut visitor = ExprPurityVisitor {
        pure,
        self_name,
        is_pure: true,
        pure_lambdas: None,
    };
    visitor.visit_expr(expr);
    visitor.is_pure
}

struct ExprPurityVisitor<'pure> {
    pure: &'pure FxHashSet<String>,
    self_name: Option<&'pure str>,
    is_pure: bool,
    pure_lambdas: Option<&'pure FxHashSet<String>>,
}

impl<'pure, 'db> Visitor<'db> for ExprPurityVisitor<'pure> {
    fn visit_expr(&mut self, expr: &MonoExpr<'db>) {
        if !self.is_pure {
            return;
        }
        match &expr.kind {
            MonoExprKind::Call {
                callee,
                args,
                origin,
            } => {
                let callee_is_pure = match origin {
                    MonoCallOrigin::Builtin(intrinsic) => intrinsic_is_pure(*intrinsic),
                    MonoCallOrigin::Source(_) | MonoCallOrigin::ByName => {
                        source_callee_is_pure(&callee.name, self.pure, self.self_name)
                    }
                };
                if !callee_is_pure {
                    self.is_pure = false;
                    return;
                }
                for arg in args {
                    self.visit_expr(arg);
                }
            }
            MonoExprKind::ClosureDispatch { callee, args }
                if matches!(&callee.kind, MonoExprKind::Var(id)
                    if self.pure_lambdas.is_some_and(|lambdas| lambdas.contains(&id.name))) =>
            {
                for arg in args {
                    self.visit_expr(arg);
                }
            }
            MonoExprKind::ClosureDispatch { .. }
            | MonoExprKind::StorageIndex { .. }
            | MonoExprKind::Error => {
                self.is_pure = false;
            }
            MonoExprKind::Lambda { .. }
            | MonoExprKind::Lit(_)
            | MonoExprKind::Var(_)
            | MonoExprKind::Proxy(_) => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn source_callee_is_pure(callee: &str, pure: &FxHashSet<String>, self_name: Option<&str>) -> bool {
    self_name == Some(callee) || pure.contains(callee)
}

pub(super) fn compute_write_effects<'db>(
    functions: &FxHashMap<String, MonoFunction<'db>>,
    storage_fields: &FxHashSet<String>,
) -> FxHashMap<String, AssignedNames> {
    let mut effects = functions
        .keys()
        .map(|name| (name.clone(), AssignedNames::empty()))
        .collect::<FxHashMap<_, _>>();
    loop {
        let mut changed = false;
        for (name, function) in functions {
            let next = function_write_effects(function, storage_fields, &effects);
            if effects.get(name) != Some(&next) {
                effects.insert(name.clone(), next);
                changed = true;
            }
        }
        if !changed {
            return effects;
        }
    }
}

fn function_write_effects<'db>(
    function: &MonoFunction<'db>,
    storage_fields: &FxHashSet<String>,
    call_effects: &FxHashMap<String, AssignedNames>,
) -> AssignedNames {
    let mut locals = function
        .params
        .iter()
        .map(|param| param.name.clone())
        .collect::<FxHashSet<_>>();
    let mut effects = AssignedNames::empty();
    collect_write_effects_in_stmts(
        &function.body,
        storage_fields,
        call_effects,
        &mut locals,
        &mut effects,
    );
    effects
}

fn collect_write_effects_in_stmts<'db>(
    stmts: &[MonoStmt<'db>],
    storage_fields: &FxHashSet<String>,
    call_effects: &FxHashMap<String, AssignedNames>,
    locals: &mut FxHashSet<String>,
    effects: &mut AssignedNames,
) {
    for stmt in stmts {
        match &stmt.kind {
            MonoStmtKind::Let { id, init, .. } => {
                if let Some(init) = init {
                    effects.merge(expr_write_effects_from_call_summaries(init, call_effects));
                }
                locals.insert(id.name.clone());
            }
            MonoStmtKind::Return(expr) => {
                if let Some(expr) = expr {
                    effects.merge(expr_write_effects_from_call_summaries(expr, call_effects));
                }
            }
            MonoStmtKind::Expr(expr) => {
                effects.merge(expr_write_effects_from_call_summaries(expr, call_effects));
            }
            MonoStmtKind::Assign { lhs, rhs, .. } => {
                if lvalue_writes_storage(lhs, storage_fields, locals) {
                    if let Some(name) = lvalue_root_name(lhs) {
                        effects.insert(name);
                    } else {
                        effects.merge(AssignedNames::All);
                    }
                }
                effects.merge(expr_write_effects_from_call_summaries(lhs, call_effects));
                effects.merge(expr_write_effects_from_call_summaries(rhs, call_effects));
            }
            MonoStmtKind::Match { scrutinees, arms } => {
                for scrutinee in scrutinees {
                    effects.merge(expr_write_effects_from_call_summaries(
                        scrutinee,
                        call_effects,
                    ));
                }
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        effects.merge(expr_write_effects_from_call_summaries(guard, call_effects));
                    }
                    let mut arm_locals = locals.clone();
                    for pat in &arm.pats {
                        collect_pat_binders(pat, &mut arm_locals);
                    }
                    collect_write_effects_in_stmts(
                        &arm.body,
                        storage_fields,
                        call_effects,
                        &mut arm_locals,
                        effects,
                    );
                }
            }
            MonoStmtKind::For {
                init,
                cond,
                post,
                body,
            } => {
                let mut loop_locals = locals.clone();
                collect_write_effects_in_stmts(
                    init,
                    storage_fields,
                    call_effects,
                    &mut loop_locals,
                    effects,
                );
                effects.merge(expr_write_effects_from_call_summaries(cond, call_effects));
                let mut post_locals = loop_locals.clone();
                collect_write_effects_in_stmts(
                    post,
                    storage_fields,
                    call_effects,
                    &mut post_locals,
                    effects,
                );
                collect_write_effects_in_stmts(
                    body,
                    storage_fields,
                    call_effects,
                    &mut loop_locals,
                    effects,
                );
            }
            MonoStmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                effects.merge(expr_write_effects_from_call_summaries(cond, call_effects));
                let mut then_locals = locals.clone();
                collect_write_effects_in_stmts(
                    then_body,
                    storage_fields,
                    call_effects,
                    &mut then_locals,
                    effects,
                );
                if let Some(else_body) = else_body {
                    let mut else_locals = locals.clone();
                    collect_write_effects_in_stmts(
                        else_body,
                        storage_fields,
                        call_effects,
                        &mut else_locals,
                        effects,
                    );
                }
            }
            MonoStmtKind::Block(body) => {
                let mut block_locals = locals.clone();
                collect_write_effects_in_stmts(
                    body,
                    storage_fields,
                    call_effects,
                    &mut block_locals,
                    effects,
                );
            }
            MonoStmtKind::Assembly(_) => effects.merge(AssignedNames::All),
            MonoStmtKind::Break | MonoStmtKind::Continue | MonoStmtKind::Error => {}
        }
    }
}

pub(super) fn expr_write_effects_from_call_summaries<'db>(
    expr: &MonoExpr<'db>,
    call_effects: &FxHashMap<String, AssignedNames>,
) -> AssignedNames {
    let mut visitor = SummaryWriteEffectsVisitor {
        call_effects,
        effects: AssignedNames::empty(),
    };
    visitor.visit_expr(expr);
    visitor.effects
}

struct SummaryWriteEffectsVisitor<'effects> {
    call_effects: &'effects FxHashMap<String, AssignedNames>,
    effects: AssignedNames,
}

impl<'effects, 'db> Visitor<'db> for SummaryWriteEffectsVisitor<'effects> {
    fn visit_expr(&mut self, expr: &MonoExpr<'db>) {
        match &expr.kind {
            MonoExprKind::Call {
                callee,
                args,
                origin,
            } => {
                for arg in args {
                    self.visit_expr(arg);
                }
                if !matches!(origin, MonoCallOrigin::Builtin(_)) {
                    self.effects.merge(
                        self.call_effects
                            .get(&callee.name)
                            .cloned()
                            .unwrap_or(AssignedNames::All),
                    );
                }
            }
            MonoExprKind::ClosureDispatch { callee, args } => {
                self.visit_expr(callee);
                for arg in args {
                    self.visit_expr(arg);
                }
                self.effects.merge(AssignedNames::All);
            }
            MonoExprKind::Lambda { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn lvalue_writes_storage(
    lhs: &MonoExpr<'_>,
    storage_fields: &FxHashSet<String>,
    locals: &FxHashSet<String>,
) -> bool {
    expr_contains_storage_index(lhs)
        || lvalue_root_name(lhs)
            .is_some_and(|name| storage_fields.contains(&name) && !locals.contains(&name))
}

fn expr_contains_storage_index(expr: &MonoExpr<'_>) -> bool {
    let mut visitor = StorageIndexFinder { found: false };
    visitor.visit_expr(expr);
    visitor.found
}

struct StorageIndexFinder {
    found: bool,
}

impl<'db> Visitor<'db> for StorageIndexFinder {
    fn visit_expr(&mut self, expr: &MonoExpr<'db>) {
        if self.found {
            return;
        }
        match &expr.kind {
            MonoExprKind::StorageIndex { .. } => {
                self.found = true;
            }
            MonoExprKind::Lambda { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

pub(super) fn storage_field_names<'db>(
    db: &'db dyn Db,
    module: &MonoModule<'db>,
) -> FxHashSet<String> {
    let mut fields = FxHashSet::default();
    for item in &module.items {
        let MonoItem::Contract(contract) = item else {
            continue;
        };
        fields.extend(
            hir_ty::legacy_storage_field_names(db, contract.def)
                .iter()
                .cloned(),
        );
    }
    fields
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn self_recursion_does_not_require_cloning_the_known_pure_set() {
        let pure = FxHashSet::from_iter(["known".to_owned()]);

        assert!(source_callee_is_pure("candidate", &pure, Some("candidate")));
        assert!(source_callee_is_pure("known", &pure, Some("candidate")));
        assert!(!source_callee_is_pure("impure", &pure, Some("candidate")));
        assert!(!source_callee_is_pure("candidate", &pure, None));
        assert_eq!(pure, FxHashSet::from_iter(["known".to_owned()]));
    }

    /// The root std name of each intrinsic. A new intrinsic fails to compile
    /// here until it is placed, and then in the test below until the
    /// checker's table (`hir_ty::comptime_eval`) knows it.
    fn std_name(intrinsic: MonoIntrinsic) -> Option<&'static str> {
        match intrinsic {
            MonoIntrinsic::PrimAddWord => Some("addWord"),
            MonoIntrinsic::PrimEqWord => Some("eqWord"),
            MonoIntrinsic::SubWord => Some("subWord"),
            MonoIntrinsic::MulWord => Some("mulWord"),
            MonoIntrinsic::GtWord => Some("gtWord"),
            MonoIntrinsic::BxorWord => Some("bxorWord"),
            MonoIntrinsic::BandWord => Some("bandWord"),
            MonoIntrinsic::BorWord => Some("borWord"),
            MonoIntrinsic::BnotWord => Some("bnotWord"),
            MonoIntrinsic::ConcatLit => Some("concatLit"),
            MonoIntrinsic::StrlenLit => Some("strlenLit"),
            MonoIntrinsic::KeccakLit => Some("keccakLit"),
            MonoIntrinsic::KeccakWordLit => Some("keccakWordLit"),
            MonoIntrinsic::RevertLit => Some("revertLit"),
            // Builtins resolved by name, not std functions: the checker reads
            // them through their own resolution.
            MonoIntrinsic::WordToInteger
            | MonoIntrinsic::WordFromInteger
            | MonoIntrinsic::IntegerAdd
            | MonoIntrinsic::IntegerSub
            | MonoIntrinsic::IntegerMul
            | MonoIntrinsic::IntegerLt
            | MonoIntrinsic::IntegerEq
            | MonoIntrinsic::MemStringFromLit => None,
        }
    }

    #[test]
    fn the_checkers_intrinsic_table_is_the_evaluators() {
        let intrinsics = [
            MonoIntrinsic::PrimAddWord,
            MonoIntrinsic::PrimEqWord,
            MonoIntrinsic::SubWord,
            MonoIntrinsic::MulWord,
            MonoIntrinsic::GtWord,
            MonoIntrinsic::BxorWord,
            MonoIntrinsic::BandWord,
            MonoIntrinsic::BorWord,
            MonoIntrinsic::BnotWord,
            MonoIntrinsic::WordToInteger,
            MonoIntrinsic::WordFromInteger,
            MonoIntrinsic::IntegerAdd,
            MonoIntrinsic::IntegerSub,
            MonoIntrinsic::IntegerMul,
            MonoIntrinsic::IntegerLt,
            MonoIntrinsic::IntegerEq,
            MonoIntrinsic::ConcatLit,
            MonoIntrinsic::StrlenLit,
            MonoIntrinsic::KeccakLit,
            MonoIntrinsic::KeccakWordLit,
            MonoIntrinsic::MemStringFromLit,
            MonoIntrinsic::RevertLit,
        ];
        let mut named = Vec::new();
        for intrinsic in intrinsics {
            let Some(name) = std_name(intrinsic) else {
                continue;
            };
            assert_eq!(MonoIntrinsic::from_std_name(name), Some(intrinsic));
            assert_eq!(
                hir_ty::comptime_eval::std_intrinsic_is_evaluable(name),
                Some(intrinsic_is_pure(intrinsic)),
                "{name}"
            );
            named.push(name);
        }
        let mut table = hir_ty::comptime_eval::STD_INTRINSIC_EVALUABILITY
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>();
        table.sort_unstable();
        named.sort_unstable();
        assert_eq!(table, named);
    }
}
