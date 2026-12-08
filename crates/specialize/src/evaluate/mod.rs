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

/// The calls of `StorageSize.size` that the slots of the fields of one contract
/// are worked out and checked from.
pub(crate) struct ContractSizes<'db> {
    /// The size of `()`, which is the slot of the first field.
    pub(crate) unit: Option<MonoExpr<'db>>,
    /// One entry for each declared field.
    pub(crate) fields: Vec<FieldSizes<'db>>,
}

/// What is folded for one field `t` that is followed by a field `u`, with each
/// call present only when the types it names are closed.
#[derive(Default)]
pub(crate) struct FieldSizes<'db> {
    /// The size of `t`.
    pub(crate) size: Option<MonoExpr<'db>>,
    /// The size of the product `(t, ())`, which std's instance for a product
    /// makes the size of `t` plus the size of `()`.
    pub(crate) alone: Option<MonoExpr<'db>>,
    /// The size of the product `(t, (u, ()))`, which the instance makes the sum
    /// of the sizes of `t` and `u`.
    pub(crate) next: Option<MonoExpr<'db>>,
}

/// The slot of each field of each contract.
///
/// The slot of a field is what `StorageSize.size` of the product of the types
/// before it folds to in the code that accesses the field. That is the sum of
/// the sizes of those types modulo 2^256 only if the library's `StorageSize` of
/// `()` is 0 and its instance for a product adds the sizes of its two types. The
/// library is read from disk and can be replaced, so neither is taken on trust:
/// the size of `()` is folded and must be 0, and for each field the size of
/// `(t, ())` must be that of `t` and the size of `(t, (u, ()))` must be the sum
/// of those of `t` and `u`, for the field's own type `t` and the type `u` of the
/// field after it. A field has no slot where the law is not seen to hold for the
/// fields before it, a size before it does not fold to a number, or the sum does
/// not fit 64 bits. Each size is folded as the evaluation of a function of its
/// own with budgets of its own, in a module whose functions are `module`'s that
/// the calls reach, separately from the evaluation that produces code, and no
/// diagnostics are reported. A size is folded once for each distinct function.
pub(crate) fn fold_field_slots<'db>(
    db: &'db dyn Db,
    module: MonoModule<'db>,
    options: EvaluateOptions,
    contracts: &[&ContractSizes<'db>],
) -> Vec<Vec<Option<u64>>> {
    let roots = contracts.iter().flat_map(|contract| {
        contract.unit.iter().chain(
            contract
                .fields
                .iter()
                .flat_map(|field| field.size.iter().chain(&field.alone).chain(&field.next)),
        )
    });
    let module = retain_called_functions(module, roots);
    let mut evaluator = Evaluator::new(db, &module, options.fuel, options.inline_depth);
    let mut folded: FxHashMap<String, Option<BigInt>> = FxHashMap::default();
    let mut fold = |expr: &MonoExpr<'db>| -> Option<BigInt> {
        let MonoExprKind::Call { callee, .. } = &expr.kind else {
            return evaluator.fold_number(expr.clone());
        };
        folded
            .entry(callee.name.clone())
            .or_insert_with(|| evaluator.fold_number(expr.clone()))
            .clone()
    };
    contracts
        .iter()
        .map(|contract| {
            let mut slots = vec![None; contract.fields.len()];
            let unit = contract.unit.as_ref().and_then(&mut fold);
            if !unit.is_some_and(|unit| unit.mod_word().is_zero()) {
                return slots;
            }
            // The sum of the sizes before the field, while the law holds for every
            // field before it.
            let mut slot = Some(BigInt::from_u64(0));
            for (at, field) in contract.fields.iter().enumerate() {
                let Some(before) = slot.take() else { break };
                slots[at] = before.to_u64();
                let Some(size) = field.size.as_ref().and_then(&mut fold) else {
                    break;
                };
                let alone = field.alone.as_ref().and_then(&mut fold);
                if !alone.is_some_and(|alone| alone.mod_word() == size.mod_word()) {
                    break;
                }
                let next_size = contract
                    .fields
                    .get(at + 1)
                    .and_then(|next| next.size.as_ref())
                    .and_then(&mut fold);
                slot = Some(before.add(&size).mod_word());
                if let Some(next_size) = next_size {
                    // The law for the pair `(t, u)`; a field without a size after
                    // it is the last that has a slot, and needs no more.
                    let pair = field.next.as_ref().and_then(&mut fold);
                    let sum = size.add(&next_size).mod_word();
                    if !pair.is_some_and(|pair| pair.mod_word() == sum) {
                        // The slot of `u` rests on the sum of `t` alone.
                        slots[at + 1] = slot.take().and_then(|slot| slot.to_u64());
                        break;
                    }
                }
            }
            slots
        })
        .collect()
}

type VEnv<'db> = FxHashMap<String, MonoExpr<'db>>;
type CEnv = FxHashSet<String>;
type TypeReg<'db> = FxHashMap<String, MonoId<'db>>;
type YulState = FxHashMap<String, BigInt>;
