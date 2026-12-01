mod assigned;
mod core;
mod dead_code;
mod effects;
mod erasure;
mod known;
mod value;
mod yul_const;

use hir::nameres::ident_text;
use hir_ty::Db;
use rustc_hash::{FxHashMap, FxHashSet};

use self::{core::Evaluator, dead_code::eliminate_dead_functions, value::BigInt};
use crate::{
    ir::{MonoExpr, MonoId, MonoItem, MonoModule, MonoTy},
    specialize::{SpecializeDiagnostic, SpecializeDiagnosticKind},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct EvaluateOptions {
    pub fuel: usize,
    pub inline_depth: usize,
}

/// The result of evaluating a module.
pub(crate) struct Evaluated<'db> {
    pub(crate) module: MonoModule<'db>,
    pub(crate) diagnostics: Vec<SpecializeDiagnostic<'db>>,
    /// The size that evaluation folded for each type whose `StorageSize` a
    /// contract field access asked for, as a decimal number.
    pub(crate) folded_field_offsets: Vec<(MonoTy<'db>, u64)>,
}

pub(crate) fn evaluate_module<'db>(
    db: &'db dyn Db,
    mut module: MonoModule<'db>,
    options: EvaluateOptions,
) -> Evaluated<'db> {
    let mut evaluator = Evaluator::new(db, &module, options.fuel, options.inline_depth);
    let mut items = Vec::with_capacity(module.items.len());
    for item in module.items {
        match item {
            MonoItem::Function(function) => {
                items.push(MonoItem::Function(evaluator.eval_function(function)));
            }
            item => items.push(item),
        }
    }
    while let Some(function) = evaluator.eval_next_clone() {
        items.push(MonoItem::Function(function));
    }
    module.items = items;
    module = eliminate_dead_functions(module);
    evaluator.flush_join_diagnostics(&module);
    if !evaluator.diagnostics.iter().any(|diagnostic| {
        matches!(
            diagnostic.kind,
            SpecializeDiagnosticKind::ComptimeEvaluationFailed { .. }
                | SpecializeDiagnosticKind::ComptimeFuelExhausted { .. }
                | SpecializeDiagnosticKind::ComptimeRecursion { .. }
                | SpecializeDiagnosticKind::ReductionRecursion { .. }
                | SpecializeDiagnosticKind::ReductionFuelExhausted { .. }
                | SpecializeDiagnosticKind::UnsupportedRuntimeFunctionChoice { .. }
        )
    }) {
        evaluator.check_integer_erasure(&module);
    }
    Evaluated {
        module,
        diagnostics: evaluator.diagnostics,
        folded_field_offsets: evaluator
            .folded_field_offsets
            .into_iter()
            .filter_map(|(ty, size)| Some((ty, size.to_u64()?)))
            .collect(),
    }
}

/// The numbers that `exprs` fold to, each as the evaluation of a function of its
/// own, in a module whose functions are `module`'s. The evaluation is separate
/// from the one that produces code: it changes nothing in `module` and reports
/// no diagnostics. An expression that does not fold to a number that fits 64
/// bits has no entry.
pub(crate) fn fold_numbers<'db>(
    db: &'db dyn Db,
    module: &MonoModule<'db>,
    options: EvaluateOptions,
    exprs: Vec<Option<MonoExpr<'db>>>,
) -> Vec<Option<u64>> {
    let mut evaluator = Evaluator::new(db, module, options.fuel, options.inline_depth);
    exprs
        .into_iter()
        .map(|expr| evaluator.fold_number(expr?)?.to_u64())
        .collect()
}

type VEnv<'db> = FxHashMap<String, MonoExpr<'db>>;
type CEnv = FxHashSet<String>;
type TypeReg<'db> = FxHashMap<String, MonoId<'db>>;
type YulState = FxHashMap<String, BigInt>;
