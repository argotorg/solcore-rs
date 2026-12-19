use hir::ast::function::{LitKind, YulExpr, YulExprKind, YulLitKind, YulStmt, YulStmtKind};
use hir_ty::Db;
use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    TypeReg, VEnv, YulState, ident_text,
    known::{int_expr, known_int},
    value::{
        BigInt, bitand_word, bitor_word, bitxor_word, not_word, sar_word, shl_word, shr_word,
        signed_word, signextend_word, word_div, word_mod, word_sdiv, word_smod,
    },
};
use crate::ir::{MonoExpr, MonoExprKind};

pub(super) fn asm_is_interpretable<'db>(db: &'db dyn Db, body: &[YulStmt<'db>]) -> bool {
    hir_ty::comptime_eval::asm_is_interpretable(db, body, true)
}

pub(super) fn asm_is_comptime_pure<'db>(db: &'db dyn Db, body: &[YulStmt<'db>]) -> bool {
    hir_ty::comptime_eval::asm_is_interpretable(db, body, false)
}

pub(super) fn venv_to_yul_state(env: &VEnv<'_>) -> YulState {
    env.iter()
        .filter_map(|(name, expr)| known_int(expr).map(|value| (name.clone(), value)))
        .collect()
}

pub(super) fn venv_to_yul_subst<'db>(
    db: &'db dyn Db,
    env: &VEnv<'db>,
) -> FxHashMap<String, YulExpr<'db>> {
    env.iter()
        .filter_map(|(name, expr)| {
            yul_lit_from_known_expr(db, expr).map(|expr| (name.clone(), expr))
        })
        .collect()
}

pub(super) fn yul_written_names<'db>(db: &'db dyn Db, body: &[YulStmt<'db>]) -> FxHashSet<String> {
    let mut names = FxHashSet::default();
    collect_yul_written_names(db, body, &mut FxHashSet::default(), &mut names);
    names
}

fn collect_yul_written_names<'db>(
    db: &'db dyn Db,
    body: &[YulStmt<'db>],
    locals: &mut FxHashSet<String>,
    names: &mut FxHashSet<String>,
) {
    for stmt in body {
        match &stmt.kind {
            YulStmtKind::Let { names: bound, .. } => {
                locals.extend(bound.iter().map(|name| ident_text(db, name)));
            }
            YulStmtKind::Assign { names: bound, .. } => {
                names.extend(
                    bound
                        .iter()
                        .map(|name| ident_text(db, name))
                        .filter(|name| !locals.contains(name)),
                );
            }
            YulStmtKind::Block(body) | YulStmtKind::If { body, .. } => {
                collect_yul_written_names(db, body, &mut locals.clone(), names);
            }
            YulStmtKind::For {
                init, post, body, ..
            } => {
                let mut loop_locals = locals.clone();
                collect_yul_written_names(db, init, &mut loop_locals, names);
                collect_yul_written_names(db, post, &mut loop_locals.clone(), names);
                collect_yul_written_names(db, body, &mut loop_locals, names);
            }
            YulStmtKind::Switch { cases, default, .. } => {
                for case in cases {
                    collect_yul_written_names(db, &case.body, &mut locals.clone(), names);
                }
                if let Some(default) = default {
                    collect_yul_written_names(db, default, &mut locals.clone(), names);
                }
            }
            // A Yul function cannot capture or mutate values from its enclosing
            // assembly block. Its parameters, returns, and locals are a separate
            // value scope and therefore do not invalidate outer known values.
            YulStmtKind::FunctionDef { .. } => {}
            YulStmtKind::Expr(_)
            | YulStmtKind::Leave
            | YulStmtKind::Break
            | YulStmtKind::Continue
            | YulStmtKind::Error => {}
        }
    }
}

fn yul_lit_from_known_expr<'db>(db: &'db dyn Db, expr: &MonoExpr<'db>) -> Option<YulExpr<'db>> {
    let span = expr.span;
    let lit = match &expr.kind {
        MonoExprKind::Lit(LitKind::Number(text)) => YulLitKind::Number(text.clone()),
        MonoExprKind::Lit(LitKind::Hex(text)) => YulLitKind::Hex(text.clone()),
        MonoExprKind::Lit(LitKind::String(text)) => YulLitKind::String(text.clone()),
        MonoExprKind::TypeAnnot { expr, .. } => return yul_lit_from_known_expr(db, expr),
        _ => return None,
    };
    let _ = db;
    Some(YulExpr {
        span,
        kind: YulExprKind::Lit(lit),
    })
}

/// Substitute literals in source order, preserving lexical shadowing. A write
/// invalidates later reads, while a nested local must not erase an outer
/// comptime value that has no runtime binding.
pub(super) fn subst_yul_block<'db>(
    db: &'db dyn Db,
    subst: &FxHashMap<String, YulExpr<'db>>,
    body: Vec<YulStmt<'db>>,
) -> Vec<YulStmt<'db>> {
    subst_yul_sequence(db, &mut subst.clone(), body)
}

fn subst_yul_sequence<'db>(
    db: &'db dyn Db,
    subst: &mut FxHashMap<String, YulExpr<'db>>,
    body: Vec<YulStmt<'db>>,
) -> Vec<YulStmt<'db>> {
    body.into_iter()
        .map(|stmt| subst_yul_stmt(db, subst, stmt))
        .collect()
}

fn subst_yul_stmt<'db>(
    db: &'db dyn Db,
    subst: &mut FxHashMap<String, YulExpr<'db>>,
    stmt: YulStmt<'db>,
) -> YulStmt<'db> {
    let span = stmt.span;
    // Only assignments to names outside the nested scope escape. In
    // particular, a same-named let in a sibling block cannot hide a write.
    let escaping = yul_written_names(db, std::slice::from_ref(&stmt));
    let kind = match stmt.kind {
        YulStmtKind::Block(body) => YulStmtKind::Block(subst_yul_block(db, subst, body)),
        YulStmtKind::Let { names, init } => {
            let init = init.map(|expr| subst_yul_expr(db, subst, expr));
            for name in &names {
                subst.remove(&ident_text(db, name));
            }
            YulStmtKind::Let { names, init }
        }
        YulStmtKind::Assign { names, value } => YulStmtKind::Assign {
            names,
            value: subst_yul_expr(db, subst, value),
        },
        YulStmtKind::Expr(expr) => YulStmtKind::Expr(subst_yul_expr(db, subst, expr)),
        YulStmtKind::If { cond, body } => YulStmtKind::If {
            cond: subst_yul_expr(db, subst, cond),
            body: subst_yul_block(db, subst, body),
        },
        YulStmtKind::For {
            init,
            cond,
            post,
            body,
        } => {
            let mut inner = subst.clone();
            // The initializer runs once and its top-level lets remain in scope
            // for the condition, body, and post block.
            let init = subst_yul_sequence(db, &mut inner, init);
            let mut repeated_writes = yul_written_names(db, &post);
            repeated_writes.extend(yul_written_names(db, &body));
            inner.retain(|name, _| !repeated_writes.contains(name));
            YulStmtKind::For {
                init,
                cond: subst_yul_expr(db, &inner, cond),
                post: subst_yul_block(db, &inner, post),
                body: subst_yul_block(db, &inner, body),
            }
        }
        YulStmtKind::Switch {
            expr,
            cases,
            default,
        } => YulStmtKind::Switch {
            expr: subst_yul_expr(db, subst, expr),
            cases: cases
                .into_iter()
                .map(|case| hir::ast::function::YulCase {
                    body: subst_yul_block(db, subst, case.body),
                    ..case
                })
                .collect(),
            default: default.map(|body| subst_yul_block(db, subst, body)),
        },
        YulStmtKind::FunctionDef {
            name,
            params,
            rets,
            body,
        } => YulStmtKind::FunctionDef {
            name,
            params,
            rets,
            // Function values are not closures over the enclosing assembly
            // substitution environment.
            body: subst_yul_block(db, &FxHashMap::default(), body),
        },
        YulStmtKind::Leave => YulStmtKind::Leave,
        YulStmtKind::Break => YulStmtKind::Break,
        YulStmtKind::Continue => YulStmtKind::Continue,
        YulStmtKind::Error => YulStmtKind::Error,
    };
    subst.retain(|name, _| !escaping.contains(name));
    YulStmt { span, kind }
}

fn subst_yul_expr<'db>(
    db: &'db dyn Db,
    subst: &FxHashMap<String, YulExpr<'db>>,
    expr: YulExpr<'db>,
) -> YulExpr<'db> {
    match expr.kind {
        YulExprKind::Ident(name) => subst
            .get(&ident_text(db, &name))
            .cloned()
            .unwrap_or(YulExpr {
                span: expr.span,
                kind: YulExprKind::Ident(name),
            }),
        YulExprKind::Call { name, args } => YulExpr {
            span: expr.span,
            kind: YulExprKind::Call {
                name,
                args: args
                    .into_iter()
                    .map(|arg| subst_yul_expr(db, subst, arg))
                    .collect(),
            },
        },
        kind => YulExpr {
            span: expr.span,
            kind,
        },
    }
}

pub(super) fn merge_yul_state<'db>(
    type_reg: &TypeReg<'db>,
    state: YulState,
    mut env: VEnv<'db>,
) -> VEnv<'db> {
    for (name, value) in state {
        if let Some(id) = type_reg.get(&name) {
            env.insert(name, int_expr(value, id.ty, id.span));
        }
    }
    env
}

pub(super) fn eval_yul_op(name: &str, values: &[BigInt]) -> Option<BigInt> {
    match (name, values) {
        ("add", [a, b]) => Some(a.add(b).mod_word()),
        ("sub", [a, b]) => Some(a.sub(b).mod_word()),
        ("mul", [a, b]) => Some(a.mul(b).mod_word()),
        ("div", [a, b]) => Some(word_div(a.clone(), b.clone())),
        ("mod", [a, b]) => Some(word_mod(a.clone(), b.clone())),
        ("sdiv", [a, b]) => Some(word_sdiv(a, b)),
        ("smod", [a, b]) => Some(word_smod(a, b)),
        ("gt", [a, b]) => Some(BigInt::from_u64(u64::from(a.mod_word() > b.mod_word()))),
        ("lt", [a, b]) => Some(BigInt::from_u64(u64::from(a.mod_word() < b.mod_word()))),
        ("sgt", [a, b]) => Some(BigInt::from_u64(u64::from(signed_word(a) > signed_word(b)))),
        ("slt", [a, b]) => Some(BigInt::from_u64(u64::from(signed_word(a) < signed_word(b)))),
        ("signextend", [byte_index, value]) => Some(signextend_word(byte_index, value)),
        ("eq", [a, b]) => Some(BigInt::from_u64(u64::from(a.mod_word() == b.mod_word()))),
        ("iszero", [a]) => Some(BigInt::from_u64(u64::from(a.mod_word().is_zero()))),
        ("and", [a, b]) => Some(bitand_word(a, b)),
        ("or", [a, b]) => Some(bitor_word(a, b)),
        ("xor", [a, b]) => Some(bitxor_word(a, b)),
        ("not", [a]) => Some(not_word(a)),
        ("shl", [sh, value]) => Some(shl_word(value, sh)),
        ("shr", [sh, value]) => Some(shr_word(value, sh)),
        ("sar", [sh, value]) => Some(sar_word(value, sh)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every EVM opcode name, so that an opcode the interpreter gains or loses
    /// is caught against the checker's table (`hir_ty::comptime_eval`).
    const EVM_OPCODES: &[&str] = &[
        "stop",
        "add",
        "sub",
        "mul",
        "div",
        "sdiv",
        "mod",
        "smod",
        "exp",
        "not",
        "lt",
        "gt",
        "slt",
        "sgt",
        "eq",
        "iszero",
        "and",
        "or",
        "xor",
        "byte",
        "shl",
        "shr",
        "sar",
        "addmod",
        "mulmod",
        "signextend",
        "keccak256",
        "pc",
        "pop",
        "mload",
        "mstore",
        "mstore8",
        "sload",
        "sstore",
        "tload",
        "tstore",
        "msize",
        "gas",
        "address",
        "balance",
        "selfbalance",
        "caller",
        "callvalue",
        "calldataload",
        "calldatasize",
        "calldatacopy",
        "codesize",
        "codecopy",
        "extcodesize",
        "extcodecopy",
        "returndatasize",
        "returndatacopy",
        "mcopy",
        "extcodehash",
        "create",
        "create2",
        "call",
        "callcode",
        "delegatecall",
        "staticcall",
        "return",
        "revert",
        "selfdestruct",
        "invalid",
        "log0",
        "log1",
        "log2",
        "log3",
        "log4",
        "chainid",
        "basefee",
        "blobbasefee",
        "blobhash",
        "origin",
        "gasprice",
        "blockhash",
        "coinbase",
        "timestamp",
        "number",
        "difficulty",
        "prevrandao",
        "gaslimit",
    ];

    #[test]
    fn the_checkers_opcode_table_is_the_interpreters() {
        for name in EVM_OPCODES {
            for arity in 0..=4 {
                let values = vec![BigInt::from_u64(1); arity];
                assert_eq!(
                    eval_yul_op(name, &values).is_some(),
                    hir_ty::comptime_eval::yul_op_is_interpretable(name, arity),
                    "{name}/{arity}"
                );
            }
        }
    }
}
