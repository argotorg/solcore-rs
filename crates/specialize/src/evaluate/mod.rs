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

use self::{
    core::Evaluator,
    dead_code::{eliminate_dead_functions, retain_called_functions},
    value::BigInt,
};
use crate::{
    ir::{MonoExpr, MonoExprKind, MonoId, MonoItem, MonoModule, MonoTy},
    specialize::{SpecializeDiagnostic, SpecializeDiagnosticKind},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct EvaluateOptions {
    pub fuel: usize,
    pub inline_depth: usize,
    /// Whether to note the sizes that contract field accesses fold (see
    /// [`Evaluated::folded_field_offsets`]).
    pub track_field_offsets: bool,
}

/// The result of evaluating a module.
pub(crate) struct Evaluated<'db> {
    pub(crate) module: MonoModule<'db>,
    pub(crate) diagnostics: Vec<SpecializeDiagnostic<'db>>,
    /// The size that evaluation folded at each contract field access, by the
    /// type whose size it is. Empty unless the options ask for it, and sizes of
    /// 2^64 or more are left out.
    pub(crate) folded_field_offsets: Vec<(MonoTy<'db>, u64)>,
}

pub(crate) fn evaluate_module<'db>(
    db: &'db dyn Db,
    mut module: MonoModule<'db>,
    options: EvaluateOptions,
) -> Evaluated<'db> {
    let mut evaluator = Evaluator::new(db, &module, options.fuel, options.inline_depth);
    evaluator.track_field_offsets = options.track_field_offsets;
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

/// The slot of each field of each contract. A contract is given as the call of
/// `StorageSize.size` for the type of each of its fields in declaration order,
/// with none for a field whose size nothing needs or that is not available. The
/// slot of a field is the sum of the sizes before it modulo 2^256, which is what
/// std's `StorageSize` of a product (the sum of the sizes of its two types)
/// computes for the types before the field. Each size is folded as the
/// evaluation of a function of its own with budgets of its own, in a module whose
/// functions are `module`'s that the calls reach. The evaluation is separate from
/// the one that produces code and reports no diagnostics. A field has no slot
/// when a size before it does not fold to a number, or when the slot does not fit
/// 64 bits.
pub(crate) fn fold_field_slots<'db>(
    db: &'db dyn Db,
    module: MonoModule<'db>,
    options: EvaluateOptions,
    contracts: Vec<Vec<Option<MonoExpr<'db>>>>,
) -> Vec<Vec<Option<u64>>> {
    let module = retain_called_functions(module, contracts.iter().flatten().flatten());
    let mut evaluator = Evaluator::new(db, &module, options.fuel, options.inline_depth);
    // The size of a type is folded once, however many fields have the type.
    let mut folded: FxHashMap<String, Option<BigInt>> = FxHashMap::default();
    contracts
        .into_iter()
        .map(|sizes| {
            let mut slot = Some(BigInt::from_u64(0));
            sizes
                .into_iter()
                .map(|size| {
                    let this = slot.take();
                    slot = match (&this, size) {
                        (Some(slot), Some(size)) => {
                            let name = match &size.kind {
                                MonoExprKind::Call { callee, .. } => Some(callee.name.clone()),
                                _ => None,
                            };
                            let size = match name {
                                Some(name) => folded
                                    .entry(name)
                                    .or_insert_with(|| evaluator.fold_number(size))
                                    .clone(),
                                None => evaluator.fold_number(size),
                            };
                            size.map(|size| slot.add(&size).mod_word())
                        }
                        _ => None,
                    };
                    this?.to_u64()
                })
                .collect()
        })
        .collect()
}

type VEnv<'db> = FxHashMap<String, MonoExpr<'db>>;
type CEnv = FxHashSet<String>;
type TypeReg<'db> = FxHashMap<String, MonoId<'db>>;
type YulState = FxHashMap<String, BigInt>;
