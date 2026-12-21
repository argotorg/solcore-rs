//! The forms the compile-time evaluator runs, shared by the checker's static
//! mirror of evaluability (`infer::comptime`) and the evaluator itself
//! (`solcore-specialize`'s `evaluate::yul_const` and `evaluate::effects`).
//!
//! Keeping the tables here, in the one place both crates read, is what stops
//! the checker and the evaluator from drifting apart: a form added to the
//! evaluator through these tables is known to the checker at once, and the
//! specializer's tests compare the two on the remaining forms.

use hir::{
    ast::function::{YulExpr, YulExprKind, YulLitKind, YulStmt, YulStmtKind},
    nameres::ident_text,
};

use crate::Db;

/// Whether the evaluator interprets the assembly `body`. Only single-name
/// assignments of the opcodes of [`yul_op_is_interpretable`] are run; with
/// `allow_memory`, also `mload` and the `mstore`/`mstore8` statements.
pub fn asm_is_interpretable<'db>(
    db: &'db dyn Db,
    body: &[YulStmt<'db>],
    allow_memory: bool,
) -> bool {
    body.iter().all(|stmt| match &stmt.kind {
        YulStmtKind::Assign { names, value } if names.len() == 1 => {
            yul_expr_is_interpretable(db, value, allow_memory)
        }
        YulStmtKind::Expr(YulExpr {
            kind: YulExprKind::Call { name, args },
            ..
        }) if allow_memory
            && ["mstore", "mstore8"].contains(&ident_text(db, name).as_str())
            && args.len() == 2 =>
        {
            args.iter()
                .all(|arg| yul_expr_is_interpretable(db, arg, allow_memory))
        }
        _ => false,
    })
}

fn yul_expr_is_interpretable<'db>(
    db: &'db dyn Db,
    expr: &YulExpr<'db>,
    allow_memory: bool,
) -> bool {
    match &expr.kind {
        YulExprKind::Ident(_) => true,
        YulExprKind::Lit(YulLitKind::Number(_) | YulLitKind::Hex(_) | YulLitKind::Bool(_)) => true,
        YulExprKind::Call { name, args } => {
            let name = ident_text(db, name);
            (allow_memory && name == "mload" && args.len() == 1
                || yul_op_is_interpretable(&name, args.len()))
                && args
                    .iter()
                    .all(|arg| yul_expr_is_interpretable(db, arg, allow_memory))
        }
        YulExprKind::Lit(YulLitKind::String(_) | YulLitKind::Error) | YulExprKind::Error => false,
    }
}

/// The opcodes the evaluator computes, by name and arity.
pub fn yul_op_is_interpretable(name: &str, arity: usize) -> bool {
    matches!(
        (name, arity),
        ("add", 2)
            | ("sub", 2)
            | ("mul", 2)
            | ("div", 2)
            | ("mod", 2)
            | ("sdiv", 2)
            | ("smod", 2)
            | ("gt", 2)
            | ("lt", 2)
            | ("sgt", 2)
            | ("slt", 2)
            | ("signextend", 2)
            | ("eq", 2)
            | ("iszero", 1)
            | ("and", 2)
            | ("or", 2)
            | ("xor", 2)
            | ("not", 1)
            | ("shl", 2)
            | ("shr", 2)
            | ("sar", 2)
    )
}

/// The functions of the root std module that the specializer replaces by an
/// intrinsic, with whether the evaluator folds the intrinsic. Their std bodies
/// are not read: `revertLit` terminates execution and is never folded.
pub const STD_INTRINSIC_EVALUABILITY: &[(&str, bool)] = &[
    ("addWord", true),
    ("subWord", true),
    ("mulWord", true),
    ("gtWord", true),
    ("bxorWord", true),
    ("bandWord", true),
    ("borWord", true),
    ("bnotWord", true),
    ("eqWord", true),
    ("concatLit", true),
    ("strlenLit", true),
    ("keccakLit", true),
    ("keccakWordLit", true),
    ("revertLit", false),
];

/// Whether the root std function `name` is an intrinsic the evaluator folds;
/// `None` when it is not an intrinsic.
pub fn std_intrinsic_is_evaluable(name: &str) -> Option<bool> {
    STD_INTRINSIC_EVALUABILITY
        .iter()
        .find(|(intrinsic, _)| *intrinsic == name)
        .map(|(_, evaluable)| *evaluable)
}
