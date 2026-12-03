//! Which IR value holds a source binding at each stamped instruction.
//!
//! Debug information at optimization level 0 can give a parameter or a local a
//! stack or virtual location only if the backend or lowering knows which value
//! it holds. Lowering tells the backend by putting a value label
//! (`sonatina_ir::ValueLabel`) on the IR value that holds the binding, and by
//! recording in each instruction's locals tag which label or compile-time
//! constant belongs to which binding while the instruction runs and once it has
//! completed. A label is a plain number, and the pair (binding, value) has one
//! number for the whole module, so a binding that was reassigned has a
//! different label for each value it held and the tag of an instruction names
//! only the label of the value that is current at that instruction.
//!
//! Finding the current value must not change the IR. The SSA builder's
//! `use_var` can insert a phi, so it is never asked for this purpose.
//! Lowering already calls it and `def_var` for the program's own reads and
//! assignments, and this module only records those events per block with the
//! instruction count at the time. Once the function's CFG is complete (just
//! before `seal_all`), a forward must-be-defined fixed point over reachable
//! blocks determines, at every event, which variables have been explicitly
//! initialized on every path from entry (excluding synthetic default zeros from
//! uninitialized declarations and copies from uninitialized variables). Reads
//! of a variable that is not definitely initialized on every path are ignored,
//! and no value (stack label or virtual constant) is recorded where a binding
//! is not definitely initialized.
//!
//! The value of a binding at an instruction is then the last resolved event in
//! the instruction's block at or before that instruction index, or, when the
//! block has none, at the end of its only predecessor. A multi-predecessor
//! block (a join or loop head) has no known value until the block itself
//! defines or reads a definitely-initialized variable. Labels are added before
//! the builder seals its blocks, so a phi removed as trivial passes its labels
//! to the non-shared value that replaces it.

use std::collections::{HashMap, HashSet, VecDeque};

use sonatina_ir::{
    BlockId, Immediate, InstId, Type, Value, ValueId, ValueLabel, builder::Variable,
};

use super::FunctionBuilderOf;
use super::tags::DebugTags;
use crate::locals::BindingValue;

/// One recorded event on a variable during lowering.
#[derive(Clone, Copy)]
struct BlockEvent {
    /// The number of instructions that existed when the event happened.
    at: u32,
    var: Variable,
    kind: EventKind,
}

#[derive(Clone, Copy)]
enum EventKind {
    /// An explicit definition (parameter binding or assignment from an
    /// initialized expression).
    Def(ValueId),
    /// A read via `use_var`. Recorded only if `var` is definitely initialized
    /// on every path reaching this point.
    Use(ValueId),
    /// An uninitialized declaration or reset; clears definite initialization.
    Unknown,
    /// An assignment `var = src` from another variable `src`: defines `var`
    /// with `value` if `src` is definitely initialized on every path reaching
    /// this point, and otherwise leaves `var` uninitialized.
    CopyFrom(Variable, ValueId),
}

/// A resolved value record after flow-sensitive definite-initialization analysis.
#[derive(Debug, Clone, Copy)]
struct Seen {
    at: u32,
    value: Option<ValueId>,
}

/// Flow-sensitive definite-initialization state and resolved value records for
/// a function.
struct ResolvedTrace {
    in_def: HashMap<BlockId, HashSet<Variable>>,
    seen: HashMap<(BlockId, Variable), Vec<Seen>>,
}

#[derive(Default)]
pub(super) struct ValueTrace {
    events: HashMap<BlockId, Vec<BlockEvent>>,
    /// The variable of each source binding that holds one word.
    variables: HashMap<u32, Variable>,
    /// The label of each (binding, value) already given one.
    labels: HashMap<(u32, ValueId), u32>,
}

impl ValueTrace {
    pub(super) fn note_def(&mut self, block: BlockId, var: Variable, at: usize, value: ValueId) {
        self.events.entry(block).or_default().push(BlockEvent {
            at: at as u32,
            var,
            kind: EventKind::Def(value),
        });
    }

    pub(super) fn note_use(&mut self, block: BlockId, var: Variable, at: usize, value: ValueId) {
        self.events.entry(block).or_default().push(BlockEvent {
            at: at as u32,
            var,
            kind: EventKind::Use(value),
        });
    }

    pub(super) fn note_unknown(&mut self, block: BlockId, var: Variable, at: usize) {
        self.events.entry(block).or_default().push(BlockEvent {
            at: at as u32,
            var,
            kind: EventKind::Unknown,
        });
    }

    pub(super) fn note_copy(
        &mut self,
        block: BlockId,
        var: Variable,
        at: usize,
        src: Variable,
        value: ValueId,
    ) {
        self.events.entry(block).or_default().push(BlockEvent {
            at: at as u32,
            var,
            kind: EventKind::CopyFrom(src, value),
        });
    }

    /// Declares that the source binding `binder` lives in `var`.
    pub(super) fn bind(&mut self, binder: u32, var: Variable) {
        self.variables.insert(binder, var);
    }

    /// Puts labels on the values that hold bindings and fills the value lists of
    /// every tag of `func`. `next_label` is the module's counter.
    pub(super) fn label(
        &mut self,
        fb: &mut FunctionBuilderOf,
        tags: &mut DebugTags,
        func: sonatina_ir::module::FuncRef,
        next_label: &mut u32,
    ) {
        if self.variables.is_empty() {
            return;
        }
        let cfg_preds = cfg_predecessors(fb);
        let reachable = reachable_blocks(fb);
        let resolved = self.resolve_defined(fb.func.layout.entry_block(), &cfg_preds, &reachable);
        // For single-predecessor walking, the entry block is also entered from
        // outside, so it never has just one predecessor.
        let mut walk_preds = cfg_preds;
        if let Some(entry) = fb.func.layout.entry_block() {
            walk_preds.entry(entry).or_default().push(entry);
        }

        let mut insts: Vec<InstId> = tags
            .insts
            .keys()
            .filter(|(owner, _)| *owner == func)
            .map(|(_, inst)| *inst)
            .collect();
        insts.sort_by_key(|inst| inst.0);
        for inst in insts {
            let block = fb.func.layout.inst_block(inst);
            let (before_set, after_set) = {
                let tag = &tags.insts[&(func, inst)];
                (tags.set(tag.before).to_vec(), tags.set(tag.after).to_vec())
            };
            let mut side = |binders: &[u32], at: u32| -> Vec<Option<BindingValue>> {
                binders
                    .iter()
                    .map(|&binder| {
                        let var = *self.variables.get(&binder)?;
                        let value = value_at(&walk_preds, &resolved, &reachable, block, var, at)?;
                        match fb.func.dfg.value(value) {
                            Value::Inst { .. } | Value::Arg { .. } => {
                                let label =
                                    *self.labels.entry((binder, value)).or_insert_with(|| {
                                        let label = *next_label;
                                        *next_label += 1;
                                        fb.func.dfg.add_value_label(value, ValueLabel(label));
                                        label
                                    });
                                Some(BindingValue::Label(label))
                            }
                            Value::Immediate { imm, .. } => {
                                immediate_word(*imm).map(BindingValue::Constant)
                            }
                            Value::Zero {
                                ty: Type::I1 | Type::I256,
                            } => Some(BindingValue::Constant([0u8; 32])),
                            _ => None,
                        }
                    })
                    .collect()
            };
            // Before the instruction runs: what was recorded before it was made.
            // Once it has completed: also what was recorded right after it,
            // before the next instruction, which is where an assignment that
            // uses its result defines the variable.
            let before = side(&before_set, inst.0);
            let after = side(&after_set, inst.0 + 1);
            let tag = tags.insts.get_mut(&(func, inst)).expect("tag exists");
            tag.before_values = before;
            tag.after_values = after;
        }
    }

    /// Computes, for every reachable block, the set of variables definitely
    /// initialized on all paths from entry, and materializes per-(block, var)
    /// value records from the raw events.
    fn resolve_defined(
        &self,
        entry: Option<BlockId>,
        cfg_preds: &HashMap<BlockId, Vec<BlockId>>,
        reachable: &HashSet<BlockId>,
    ) -> ResolvedTrace {
        let Some(entry) = entry else {
            return ResolvedTrace {
                in_def: HashMap::new(),
                seen: HashMap::new(),
            };
        };
        let mut all_vars: HashSet<Variable> = HashSet::new();
        for (&block, events) in &self.events {
            if !reachable.contains(&block) {
                continue;
            }
            for ev in events {
                all_vars.insert(ev.var);
                if let EventKind::CopyFrom(src, _) = ev.kind {
                    all_vars.insert(src);
                }
            }
        }
        let mut blocks: Vec<BlockId> = reachable.iter().copied().collect();
        blocks.sort_by_key(|block| block.0);

        let transfer = |initial: &HashSet<Variable>, block: BlockId| -> HashSet<Variable> {
            let mut state = initial.clone();
            if let Some(events) = self.events.get(&block) {
                for ev in events {
                    match ev.kind {
                        EventKind::Def(_) => {
                            state.insert(ev.var);
                        }
                        EventKind::Unknown => {
                            state.remove(&ev.var);
                        }
                        EventKind::CopyFrom(src, _) => {
                            if state.contains(&src) {
                                state.insert(ev.var);
                            } else {
                                state.remove(&ev.var);
                            }
                        }
                        EventKind::Use(_) => {}
                    }
                }
            }
            state
        };

        let mut in_def: HashMap<BlockId, HashSet<Variable>> = HashMap::new();
        let mut out_def: HashMap<BlockId, HashSet<Variable>> = HashMap::new();
        for &block in &blocks {
            let init = if block == entry {
                HashSet::new()
            } else {
                all_vars.clone()
            };
            let out = transfer(&init, block);
            in_def.insert(block, init);
            out_def.insert(block, out);
        }

        loop {
            let mut changed = false;
            for &block in &blocks {
                if block == entry {
                    continue;
                }
                let mut preds = cfg_preds
                    .get(&block)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|pred| reachable.contains(pred));
                let next_in = match preds.next() {
                    Some(first) => {
                        let mut inter = out_def[&first].clone();
                        for pred in preds {
                            let pred_out = &out_def[&pred];
                            inter.retain(|var| pred_out.contains(var));
                        }
                        inter
                    }
                    None => HashSet::new(),
                };
                if next_in != in_def[&block] {
                    let next_out = transfer(&next_in, block);
                    in_def.insert(block, next_in);
                    out_def.insert(block, next_out);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut seen: HashMap<(BlockId, Variable), Vec<Seen>> = HashMap::new();
        for &block in &blocks {
            let mut state = in_def[&block].clone();
            let Some(events) = self.events.get(&block) else {
                continue;
            };
            for ev in events {
                match ev.kind {
                    EventKind::Def(val) => {
                        state.insert(ev.var);
                        seen.entry((block, ev.var)).or_default().push(Seen {
                            at: ev.at,
                            value: Some(val),
                        });
                    }
                    EventKind::Unknown => {
                        state.remove(&ev.var);
                        seen.entry((block, ev.var)).or_default().push(Seen {
                            at: ev.at,
                            value: None,
                        });
                    }
                    EventKind::CopyFrom(src, val) => {
                        if state.contains(&src) {
                            state.insert(ev.var);
                            seen.entry((block, ev.var)).or_default().push(Seen {
                                at: ev.at,
                                value: Some(val),
                            });
                        } else {
                            state.remove(&ev.var);
                            seen.entry((block, ev.var)).or_default().push(Seen {
                                at: ev.at,
                                value: None,
                            });
                        }
                    }
                    EventKind::Use(val) => {
                        if state.contains(&ev.var) {
                            seen.entry((block, ev.var)).or_default().push(Seen {
                                at: ev.at,
                                value: Some(val),
                            });
                        }
                    }
                }
            }
        }
        ResolvedTrace { in_def, seen }
    }
}

/// The value of `var` in `block` among the resolved records at or before
/// instruction index `at`, or, when the block has none and `var` is definitely
/// initialized on entry to `block`, at the end of its only predecessor.
fn value_at(
    predecessors: &HashMap<BlockId, Vec<BlockId>>,
    resolved: &ResolvedTrace,
    reachable: &HashSet<BlockId>,
    block: BlockId,
    var: Variable,
    at: u32,
) -> Option<ValueId> {
    if !reachable.contains(&block) {
        return None;
    }
    let mut block = block;
    let mut at = at;
    let mut visited = HashSet::new();
    loop {
        if let Some(entry) = resolved
            .seen
            .get(&(block, var))
            .and_then(|entries| entries.iter().rev().find(|entry| entry.at <= at))
        {
            return entry.value;
        }
        if !resolved
            .in_def
            .get(&block)
            .is_some_and(|defined| defined.contains(&var))
        {
            return None;
        }
        if !visited.insert(block) {
            return None;
        }
        match predecessors.get(&block).map(Vec::as_slice) {
            Some(&[only]) if only != block => {
                block = only;
                at = u32::MAX;
            }
            _ => return None,
        }
    }
}

fn immediate_word(imm: Immediate) -> Option<[u8; 32]> {
    match imm {
        Immediate::I1(flag) => {
            let mut word = [0u8; 32];
            word[31] = u8::from(flag);
            Some(word)
        }
        Immediate::I256(val) => Some(val.to_u256().to_big_endian()),
        _ => None,
    }
}

/// The blocks reachable from the entry block by CFG terminator edges.
fn reachable_blocks(fb: &FunctionBuilderOf) -> HashSet<BlockId> {
    let mut visited = HashSet::new();
    let Some(entry) = fb.func.layout.entry_block() else {
        return visited;
    };
    let mut queue = VecDeque::new();
    visited.insert(entry);
    queue.push_back(entry);
    while let Some(block) = queue.pop_front() {
        let Some(last) = fb.func.layout.last_inst_of(block) else {
            continue;
        };
        let Some(info) = fb.func.dfg.branch_info(last) else {
            continue;
        };
        for dest in info.dests() {
            if visited.insert(dest) {
                queue.push_back(dest);
            }
        }
    }
    visited
}

/// The distinct CFG predecessors of every block, from the terminators made so far.
fn cfg_predecessors(fb: &FunctionBuilderOf) -> HashMap<BlockId, Vec<BlockId>> {
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for block in fb.func.layout.iter_block() {
        let Some(last) = fb.func.layout.last_inst_of(block) else {
            continue;
        };
        let Some(info) = fb.func.dfg.branch_info(last) else {
            continue;
        };
        for dest in info.dests() {
            let list = preds.entry(dest).or_default();
            if !list.contains(&block) {
                list.push(block);
            }
        }
    }
    preds
}
