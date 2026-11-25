//! Which IR value holds a source binding at each stamped instruction.
//!
//! Debug information at optimization level 0 can give a parameter or a local a
//! stack location only if the backend knows which machine value it is. Lowering
//! tells it by putting a value label (`sonatina_ir::ValueLabel`) on the IR
//! value that holds the binding, and by recording in each instruction's locals
//! tag which label belongs to which binding while the instruction runs and once
//! it has completed. A label is a plain number, and the pair (binding, value)
//! has one number for the whole module, so a binding that was reassigned has a
//! different label for each value it held and the tag of an instruction names
//! only the label of the value that is current at that instruction.
//!
//! Finding the current value must not change the IR. The SSA builder's
//! `use_var` can insert a phi, so it is never asked for this purpose.
//! Lowering already calls it and `def_var` for the program's own reads and
//! assignments, and this module only records what they returned together with
//! whether a variable has been definitely initialized on every path reaching
//! each block (a forward must-be-defined fixed point). Labels are added to
//! values just before the builder seals its blocks, so a phi that the builder
//! removes as trivial passes its labels to the value that replaces it.

use std::collections::{HashMap, HashSet};

use sonatina_ir::{BlockId, InstId, Value, ValueId, ValueLabel, builder::Variable};

use super::FunctionBuilderOf;
use super::tags::DebugTags;

/// One event recorded for a variable in a block.
#[derive(Clone, Copy)]
enum EventKind {
    Def(ValueId),
    Use(ValueId),
    Unknown,
    CopyFrom(Variable, ValueId),
}

#[derive(Clone, Copy)]
struct BlockEvent {
    at: u32,
    var: Variable,
    kind: EventKind,
}

#[derive(Debug, Clone, Copy)]
struct Seen {
    at: u32,
    value: Option<ValueId>,
}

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
        src: Variable,
        at: usize,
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

    /// Puts labels on the values that hold bindings and fills the label lists of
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
        let reachable = reachable_blocks(fb);
        let predecessors = predecessors(fb);
        let resolved = self.resolve_defined(fb, &reachable, &predecessors);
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
            let mut side = |binders: &[u32], at: u32| -> Vec<Option<u32>> {
                binders
                    .iter()
                    .map(|&binder| {
                        let var = *self.variables.get(&binder)?;
                        let value = value_at(&predecessors, &resolved, &reachable, block, var, at)?;
                        if !matches!(
                            fb.func.dfg.value(value),
                            Value::Inst { .. } | Value::Arg { .. }
                        ) {
                            return None;
                        }
                        let label = *self.labels.entry((binder, value)).or_insert_with(|| {
                            let label = *next_label;
                            *next_label += 1;
                            fb.func.dfg.add_value_label(value, ValueLabel(label));
                            label
                        });
                        Some(label)
                    })
                    .collect()
            };
            let before = side(&before_set, inst.0);
            let after = side(&after_set, inst.0 + 1);
            let tag = tags.insts.get_mut(&(func, inst)).expect("tag exists");
            tag.before_labels = before;
            tag.after_labels = after;
        }
    }

    fn resolve_defined(
        &self,
        fb: &FunctionBuilderOf,
        reachable: &HashSet<BlockId>,
        predecessors: &HashMap<BlockId, Vec<BlockId>>,
    ) -> ResolvedTrace {
        let mut all_vars: HashSet<Variable> = self.variables.values().copied().collect();
        for events in self.events.values() {
            for ev in events {
                all_vars.insert(ev.var);
                if let EventKind::CopyFrom(src, _) = ev.kind {
                    all_vars.insert(src);
                }
            }
        }
        let blocks: Vec<BlockId> = fb
            .func
            .layout
            .iter_block()
            .filter(|b| reachable.contains(b))
            .collect();
        let entry = fb.func.layout.entry_block();
        let mut in_def: HashMap<BlockId, HashSet<Variable>> = HashMap::new();
        let mut out_def: HashMap<BlockId, HashSet<Variable>> = HashMap::new();
        for &block in &blocks {
            if Some(block) == entry {
                in_def.insert(block, HashSet::new());
            } else {
                in_def.insert(block, all_vars.clone());
            }
            out_def.insert(block, all_vars.clone());
        }

        let transfer = |block: BlockId, mut state: HashSet<Variable>| -> HashSet<Variable> {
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

        let mut changed = true;
        while changed {
            changed = false;
            for &block in &blocks {
                let new_in = if Some(block) == entry {
                    HashSet::new()
                } else {
                    let preds: Vec<BlockId> = predecessors
                        .get(&block)
                        .into_iter()
                        .flatten()
                        .copied()
                        .filter(|p| reachable.contains(p))
                        .collect();
                    if let Some((&first, rest)) = preds.split_first() {
                        let mut acc = out_def[&first].clone();
                        for pred in rest {
                            let pred_out = &out_def[pred];
                            acc.retain(|v| pred_out.contains(v));
                        }
                        acc
                    } else {
                        HashSet::new()
                    }
                };
                if new_in != in_def[&block] {
                    in_def.insert(block, new_in.clone());
                    changed = true;
                }
                let new_out = transfer(block, new_in);
                if new_out != out_def[&block] {
                    out_def.insert(block, new_out);
                    changed = true;
                }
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

fn reachable_blocks(fb: &FunctionBuilderOf) -> HashSet<BlockId> {
    let mut visited = HashSet::new();
    let Some(entry) = fb.func.layout.entry_block() else {
        return visited;
    };
    let mut stack = vec![entry];
    while let Some(block) = stack.pop() {
        if !visited.insert(block) {
            continue;
        }
        let Some(last) = fb.func.layout.last_inst_of(block) else {
            continue;
        };
        let Some(info) = fb.func.dfg.branch_info(last) else {
            continue;
        };
        for dest in info.dests() {
            stack.push(dest);
        }
    }
    visited
}

/// The distinct predecessors of every block, from the terminators made so far.
fn predecessors(fb: &FunctionBuilderOf) -> HashMap<BlockId, Vec<BlockId>> {
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    // The entry block is also entered from outside, so it never has just one
    // predecessor.
    if let Some(entry) = fb.func.layout.entry_block() {
        preds.entry(entry).or_default().push(entry);
    }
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
