//! The visible source bindings around each instruction that lowering stamped.

use std::collections::{HashMap, HashSet};

use sonatina_ir::{InstId, module::FuncRef};

use crate::{
    functions::FunctionInfo,
    locals::{BindingValue, Frame, LocalsTag},
};

/// A set of visible bindings, as the id [`DebugTags::intern`] gave it.
pub(super) type SetId = u32;

/// What lowering recorded about one instruction.
#[derive(Debug, Clone)]
pub(super) struct InstTag {
    pub(super) before: SetId,
    pub(super) after: SetId,
    pub(super) frame: Frame,
    /// The value label or constant word of each binding of `before`, in the
    /// order of the set, or empty before lowering of the function has finished.
    pub(super) before_values: Vec<Option<BindingValue>>,
    /// Likewise for `after`.
    pub(super) after_values: Vec<Option<BindingValue>>,
}

/// The visible binding sets of a module and the tag of every instruction that
/// has an origin. Binding sets are interned: lowering compares and copies ids.
#[derive(Debug, Default)]
pub(crate) struct DebugTags {
    sets: Vec<Vec<u32>>,
    ids: HashMap<Vec<u32>, SetId>,
    pub(super) insts: HashMap<(FuncRef, InstId), InstTag>,
    /// The instructions that return from their function.
    pub(super) returns: HashSet<(FuncRef, InstId)>,
    /// The instructions that revert the transaction.
    pub(super) reverts: HashSet<(FuncRef, InstId)>,
    /// Every function of the module.
    pub(crate) functions: Vec<FunctionInfo>,
}

impl DebugTags {
    /// The id of the set of bindings `set`, which lists binder ids in the order
    /// they were bound.
    pub(super) fn intern(&mut self, set: &[u32]) -> SetId {
        if let Some(id) = self.ids.get(set) {
            return *id;
        }
        let id = self.sets.len() as SetId;
        self.sets.push(set.to_vec());
        self.ids.insert(set.to_vec(), id);
        id
    }

    /// The binder ids of an interned set.
    pub(super) fn set(&self, id: SetId) -> &[u32] {
        &self.sets[id as usize]
    }

    /// Whether `inst` of `func` returns from the function.
    pub(crate) fn is_return(&self, func: FuncRef, inst: InstId) -> bool {
        self.returns.contains(&(func, inst))
    }

    /// Whether `inst` of `func` reverts the transaction.
    pub(crate) fn is_revert(&self, func: FuncRef, inst: InstId) -> bool {
        self.reverts.contains(&(func, inst))
    }

    /// The tag of `inst` of `func`, when lowering gave the instruction one.
    pub(crate) fn tag(&self, func: FuncRef, inst: InstId) -> Option<LocalsTag> {
        let tag = self.insts.get(&(func, inst))?;
        let before = self.sets[tag.before as usize].clone();
        let after = self.sets[tag.after as usize].clone();
        let values = |values: &[Option<BindingValue>], ids: &[u32]| {
            if values.len() == ids.len() {
                values.to_vec()
            } else {
                vec![None; ids.len()]
            }
        };
        Some(LocalsTag {
            inst: inst.0,
            before_values: values(&tag.before_values, &before),
            after_values: values(&tag.after_values, &after),
            before,
            after,
            frame: tag.frame,
        })
    }
}
