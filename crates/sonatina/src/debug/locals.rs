//! The parameters and local variables that are in scope after each opcode.
//!
//! Lowering tags every IR instruction that has an origin with the source
//! bindings visible before it and after it (`crate::locals`). The ethdebug
//! format gives an instruction's context as it holds after the instruction
//! executes, so each opcode of the runtime code gets the bindings that hold
//! once it has run, and a debugger that stops before an opcode reads the list
//! of the opcode before it.
//!
//! An IR instruction becomes several opcodes, a run of consecutive opcodes with
//! the same tag. Every opcode of a run but the last gets the bindings visible
//! before the instruction, the last gets those visible after it (further
//! narrowed to the bindings that remain in scope at the next mapped opcode in
//! the same block, so straight-line transitions into inlined code do not leak
//! the caller's locals). The difference is the instruction that completes a
//! `let`. A block-head `JUMPDEST` immediately before a verified tagged
//! instruction in the same block takes that instruction's `before` bindings and
//! values.
//!
//! A list is left out rather than guessed: an opcode whose bindings are not
//! known gets the fields of the contract and no locals.
//!
//! A parameter or local whose type has a [`stored_width`] gets a stack pointer
//! where `stack` can say which word of the stack holds it after the opcode
//! (including dead values while they remain on the stack, and the deepest copy
//! when multiple stack slots hold the same backend value), or a `virtual`
//! pointer when lowering knows it is a compile-time constant (and the
//! instruction's opcodes were not split across runs by a peephole rewrite).
//! Both stack and virtual pointers name the same low `n` bytes that storage
//! pointers name: `offset = 32 - n` and `length = n` on a stack slot when
//! `n < 32` (whole slot for `n == 32`), and an `n`-byte big-endian hex literal
//! for a `virtual` region. A binding without a known value, or whose labelled
//! value is not found on the stack as one backend value, is listed with its
//! type and no pointer.
//!
//! Only the std types that `stored_width` names count as one word (`word`,
//! `bool`, `uint8`..`uint256`, `int8`..`int256`, `address`, `bytes32`). A
//! binding of any other type, such as a data type that the program declares,
//! has no pointer, whatever its constructors. For a type of two or more
//! constructors the writer does not state which word of the stack holds the
//! discriminant, and the case numbers of its description are no claim about one.

use std::collections::{HashMap, HashSet};

use ethdebug::{ByteRange, Pointer, Variable};
use hir::ast::function::{ExprKind as HirExprKind, FuncBody};
use hull::{SourceBinder, origin::ResolvedOrigin};
use parser::parse_file_to_hir;

use super::{
    Binding, Missing, Resources, stack,
    types::{Env, ValueRepr, locate, stored_repr},
};
use crate::{BindingValue, CompiledSection, LocalsTag, PcRange};

const WORD_BYTES: u8 = 32;
const STOP: u8 = 0x00;
const JUMP: u8 = 0x56;
const JUMPI: u8 = 0x57;
const JUMPDEST: u8 = 0x5b;
const RETURN: u8 = 0xf3;
const REVERT: u8 = 0xfd;
const INVALID: u8 = 0xfe;
const SELFDESTRUCT: u8 = 0xff;

/// Where a binding's declaring function is written: the url of its file, the
/// function's byte range, and the start offset of the binding's declaration.
struct FunctionText {
    url: String,
    start: u32,
    end: u32,
    decl_start: u32,
}

impl FunctionText {
    fn of<'db>(env: &Env<'_, 'db>, binder: &SourceBinder<'db>) -> Self {
        let absolute = binder.function.resolve_to_absolute(env.db);
        let decl = binder.declaration.resolve_to_absolute(env.db);
        Self {
            url: absolute.file.url(env.db).as_str().to_owned(),
            start: absolute.start.as_u32(),
            end: absolute.end.as_u32(),
            decl_start: decl.start.as_u32(),
        }
    }

    fn contains(
        &self,
        origin: &ResolvedOrigin,
        lambdas: &HashMap<String, Vec<(u32, u32)>>,
    ) -> bool {
        if self.url != origin.url || origin.start < self.start || origin.end > self.end {
            return false;
        }
        // A binding cannot be in scope on a source range that ends before its
        // own declaring identifier starts.
        if origin.end <= self.decl_start {
            return false;
        }
        // Code inside a lambda lexically nested within this function belongs to
        // the lambda's scope, not the enclosing function's frame.
        if let Some(spans) = lambdas.get(&self.url)
            && spans.iter().any(|&(ls, le)| {
                self.start <= ls
                    && le <= self.end
                    && (ls, le) != (self.start, self.end)
                    && ls <= origin.start
                    && origin.end <= le
            })
        {
            return false;
        }
        true
    }
}

/// The text ranges of all lambda expressions in every file referenced by
/// `binders`, keyed by file url.
fn lambda_spans<'db>(
    env: &Env<'_, 'db>,
    binders: &[SourceBinder<'db>],
) -> HashMap<String, Vec<(u32, u32)>> {
    fn walk<'db>(db: &'db dyn hir_ty::Db, body: FuncBody<'db>, found: &mut Vec<(u32, u32)>) {
        for (_, expr) in body.exprs(db).iter() {
            if let HirExprKind::Lambda { body, .. } = &expr.kind {
                let range = expr.span.resolve_to_absolute(db);
                found.push((range.start.as_u32(), range.end.as_u32()));
                walk(db, *body, found);
            }
        }
    }
    let db = env.db;
    let mut by_url: HashMap<String, Vec<(u32, u32)>> = HashMap::new();
    let mut seen_files = HashSet::new();
    for binder in binders {
        let file = binder.function.resolve_to_absolute(db).file;
        let url = file.url(db).as_str().to_owned();
        if !seen_files.insert(url.clone()) {
            continue;
        }
        let module = parse_file_to_hir(db, file).module(db);
        let mut found = Vec::new();
        for body in hir::nameres::resolve_module(db, module).bodies {
            for expr in body.exprs {
                walk(db, expr.body, &mut found);
            }
        }
        found.sort();
        found.dedup();
        if !found.is_empty() {
            by_url.insert(url, found);
        }
    }
    by_url
}

/// An opcode of the code region and the range of the byte map that holds it.
struct Op<'a> {
    pc: u32,
    byte: u8,
    range: &'a PcRange,
}

impl Op<'_> {
    fn tag(&self) -> Option<&LocalsTag> {
        self.range.debug.tag.as_ref()
    }

    /// The IR function and block that the opcode belongs to.
    fn place(&self) -> (&str, u32) {
        (&self.range.debug.func, self.range.debug.block)
    }

    /// An opcode that ends straight-line execution: the next opcode to run need
    /// not be the next in the code, so what holds after it is not what holds
    /// after the opcode before it.
    fn transfers_control(&self) -> bool {
        matches!(
            self.byte,
            STOP | JUMP | JUMPI | RETURN | REVERT | INVALID | SELFDESTRUCT
        )
    }
}

/// The opcodes of the code region, each with the range of the byte map that
/// holds it.
fn opcodes<'a>(code: &[u8], section: &'a CompiledSection) -> Vec<Op<'a>> {
    let mut ops = Vec::new();
    let mut range = 0;
    for pc in ethdebug::instruction_offsets(code) {
        while section.map[range].end <= pc {
            range += 1;
        }
        ops.push(Op {
            pc,
            byte: code[pc as usize],
            range: &section.map[range],
        });
    }
    ops
}

/// Why an opcode lists no parameter or local at all.
fn unlisted(op: &Op<'_>) -> &'static str {
    match (op.tag(), op.byte) {
        (Some(_), JUMP | JUMPI) => "a jump, whose target is not known",
        (Some(tag), _) if tag.before.is_empty() && tag.after.is_empty() => {
            "no binding is visible in the tag"
        }
        (Some(_), _) => "the code is generated or lies outside the function of the bindings",
        (None, _) if op.transfers_control() => "a jump or halt that belongs to no instruction",
        (None, JUMPDEST) => "a JUMPDEST with no user neighbour to take a list from",
        (None, _) => "code between instructions with no user neighbour to take a list from",
    }
}

/// A binding of a list, as its binder id and the value (stack label or constant
/// word) that holds it, when lowering knows one.
type Bound = (u32, Option<BindingValue>);

/// Where a one-word binding lives after an opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Loc {
    Stack(u64),
    Virtual([u8; 32]),
}

/// Resolves a compile-time constant binding to a virtual location, refusing
/// opcodes split by a peephole rewrite or words with non-canonical upper bytes
/// for the variable's type.
fn resolve_constant_loc(
    repr: ValueRepr,
    word: [u8; 32],
    cells_none: bool,
    missing: stack::StackMiss,
) -> Result<Loc, &'static str> {
    if cells_none && missing == stack::StackMiss::SplitRuns {
        Err(missing.as_str())
    } else if !repr.is_canonical(word) {
        Err("the constant has non-canonical upper bytes")
    } else {
        Ok(Loc::Virtual(word))
    }
}

/// The bindings, as binder ids in the order they were bound, that hold after
/// each opcode of `code`, or `None` where they are not known. `keep` says whether
/// a binding may be listed at the code of a range: the tags of lowering are
/// about what is visible in the machine's frame, and `keep` narrows them to what
/// is visible in the source at that range.
fn bindings_after(
    ops: &[Op<'_>],
    verified_jumpdest: &[bool],
    keep: &dyn Fn(&PcRange, u32) -> bool,
) -> Vec<(u32, Option<Vec<Bound>>)> {
    // The bindings of `set` that `keep` allows, each with its recorded value.
    let kept = |range: &PcRange, set: &[u32], values: &[Option<BindingValue>]| -> Vec<Bound> {
        set.iter()
            .enumerate()
            .filter(|&(_, &id)| keep(range, id))
            .map(|(at, &id)| (id, values.get(at).copied().flatten()))
            .collect()
    };

    // Opcodes of one IR instruction are consecutive and share its tag.
    let same_instruction = |a: &Op<'_>, b: &Op<'_>| match (a.tag(), b.tag()) {
        (Some(x), Some(y)) => x.inst == y.inst && a.range.debug.func == b.range.debug.func,
        _ => false,
    };

    // For the last opcode of a non-control-transferring instruction, ETHDebug
    // applies its context when paused before the next opcode to execute. Find
    // the next mapped opcode in the same function (stopping at an unmapped
    // control transfer, so straight-line cross-block fallthrough across an
    // elided jump is also covered) so straight-line transitions into inlined
    // callee, lambda, library, or generated code do not advertise the caller's
    // locals.
    let mut next_mapped: Vec<Option<&PcRange>> = vec![None; ops.len()];
    let mut upcoming_mapped: Option<(&Op<'_>, &PcRange)> = None;
    for (i, op) in ops.iter().enumerate().rev() {
        next_mapped[i] = upcoming_mapped
            .filter(|(next, _)| {
                !op.range.debug.func.is_empty() && next.range.debug.func == op.range.debug.func
            })
            .map(|(_, range)| range);
        if op.range.origin.is_ok() {
            upcoming_mapped = Some((op, op.range));
        } else if op.transfers_control() {
            upcoming_mapped = None;
        }
    }

    let mut after: Vec<Option<Vec<Bound>>> = vec![None; ops.len()];
    for (i, op) in ops.iter().enumerate() {
        let Some(tag) = op.tag() else { continue };
        // After a call or a return the next opcode to run is in another
        // frame, and a branch, a `break` or a `continue` may leave scopes (the
        // end of a loop or of a block): a jump says nothing about the bindings
        // at its target, wherever it goes. Its list would be the statement's,
        // which holds the bindings of the scope that the jump leaves.
        if matches!(op.byte, JUMP | JUMPI) {
            continue;
        }
        let last = ops
            .get(i + 1)
            .is_none_or(|next| !same_instruction(op, next));
        after[i] = Some(if last {
            let mut bound = kept(op.range, &tag.after, &tag.after_values);
            if !op.transfers_control()
                && let Some(next) = next_mapped[i]
            {
                bound.retain(|&(id, _)| keep(next, id));
            }
            bound
        } else {
            kept(op.range, &tag.before, &tag.before_values)
        });
    }

    // The next tagged opcode of the same function and block, for glue code that
    // comes first in its block (a label, say). Glue is not an instruction that
    // lowering labelled, so what it lists has no labels.
    let unlabelled =
        |bound: Vec<Bound>| -> Vec<Bound> { bound.into_iter().map(|(id, _)| (id, None)).collect() };
    let mut next_before: Vec<Option<Vec<Bound>>> = vec![None; ops.len()];
    let mut upcoming: Option<(&Op<'_>, &LocalsTag)> = None;
    for (i, op) in ops.iter().enumerate().rev() {
        next_before[i] = upcoming
            .filter(|(next, _)| next.place() == op.place())
            .map(|(next, tag)| unlabelled(kept(next.range, &tag.before, &[])));
        if let Some(tag) = op.tag() {
            upcoming = Some((op, tag));
        }
    }

    for i in 0..ops.len() {
        if ops[i].tag().is_some() {
            continue;
        }
        // A block-head JUMPDEST whose immediately following opcode starts a
        // verified tagged instruction of the same function and block leaves the
        // stack and bindings unchanged, so its post-state is that instruction's
        // before list with its recorded values.
        let first_in_block = i == 0 || ops[i - 1].place() != ops[i].place();
        if ops[i].byte == JUMPDEST
            && verified_jumpdest[i]
            && first_in_block
            && let Some(next) = ops.get(i + 1)
            && next.place() == ops[i].place()
            && let Some(tag) = next.tag()
        {
            after[i] = Some(kept(next.range, &tag.before, &tag.before_values));
            continue;
        }
        // Code the compiler placed between instructions: it runs in the state
        // of the opcode before it, unless that one decided where control goes.
        after[i] = if ops[i].transfers_control() {
            None
        } else {
            i.checked_sub(1)
                .filter(|&prev| {
                    ops[prev].place() == ops[i].place() && !ops[prev].transfers_control()
                })
                .and_then(|prev| after[prev].clone().map(unlabelled))
                .or_else(|| next_before[i].clone())
        };
    }
    ops.iter()
        .zip(after)
        .map(|(op, set)| (op.pc, set))
        .collect()
}

/// The bindings of `set` that are in scope, in the order they were bound. Of
/// several bindings of one name only the one bound last is: the innermost wins.
fn visible<'a>(set: &[u32], name: impl Fn(u32) -> &'a str) -> Vec<u32> {
    let mut seen = HashSet::new();
    let mut out: Vec<u32> = set
        .iter()
        .rev()
        .copied()
        .filter(|&id| seen.insert(name(id)))
        .collect();
    out.reverse();
    out
}

/// Adds to `lists` the list of every distinct set of bindings, and returns the
/// list that holds after each opcode: the fields, without those that a visible
/// local hides, then the parameters and locals.
///
/// `fields` is the list of every instruction without locals, which is the list
/// at index `fields_list` of `lists`.
pub(super) fn per_opcode<'db>(
    env: &Env<'_, 'db>,
    resources: &mut Resources<'db>,
    binders: &[SourceBinder<'db>],
    code: &[u8],
    section: &CompiledSection,
    lists: &mut Vec<Vec<Variable>>,
    fields_list: u32,
) -> Vec<(u32, u32)> {
    let fields = lists[fields_list as usize].clone();
    let functions: Vec<FunctionText> = binders
        .iter()
        .map(|binder| FunctionText::of(env, binder))
        .collect();
    let lambdas = lambda_spans(env, binders);
    // The value representation of each binding that fits in one word (in
    // storage or on the stack), or `None` when the type is not a one-word
    // elementary type.
    let reprs: Vec<Option<ValueRepr>> = binders
        .iter()
        .map(|binder| stored_repr(env, binder.ty))
        .collect();
    let mut variables: HashMap<(u32, Option<Loc>), Variable> = HashMap::new();
    let mut by_set: HashMap<Vec<(u32, Option<Loc>)>, u32> = HashMap::new();
    // A binding is listed only where the statement was written inside the
    // function that declares it (and not inside a nested lambda or before the
    // declaration): the code of a function or lambda that specialization
    // inlined into another has the other function's bindings in the machine and
    // not in its source.
    let contained = |range: &PcRange, id: u32| -> bool {
        let Ok(stamp) = &range.origin else {
            return false;
        };
        let Ok(origin) = ResolvedOrigin::parse(stamp) else {
            return false;
        };
        origin.generated.is_none() && functions[id as usize].contains(&origin, &lambdas)
    };
    let ops = opcodes(code, section);
    let stacks = stack::stacks_after(
        &ops.iter()
            .map(|op| stack::Opcode {
                byte: op.byte,
                range: op.range,
            })
            .collect::<Vec<_>>(),
        section,
    );
    // Only to tell, in the record of what is missing, a value that no plan ever
    // listed from one that the plan lists elsewhere.
    let planned = resources
        .missing
        .is_some()
        .then(|| stack::planned_labels(section));
    let verified_jumpdest: Vec<bool> = ops
        .iter()
        .zip(&stacks.after)
        .map(|(op, cells)| op.byte == JUMPDEST && cells.is_some())
        .collect();
    bindings_after(&ops, &verified_jumpdest, &contained)
        .into_iter()
        .zip(&stacks.after)
        .enumerate()
        .map(|(at, ((pc, set), cells))| {
            let Some(set) = set.filter(|set| !set.is_empty()) else {
                if let Some(missing) = &mut resources.missing {
                    missing.push(Missing {
                        contract: String::new(),
                        pc,
                        binding: None,
                        reason: unlisted(&ops[at]),
                    });
                }
                return (pc, fields_list);
            };
            // The location of each binding of one word whose value is on the
            // stack as one backend value or is a compile-time constant after
            // the opcode, or why there is none.
            let located: Vec<(u32, Result<Loc, &'static str>)> = set
                .iter()
                .map(|&(id, value)| {
                    let loc = if let Some(repr) = reprs[id as usize] {
                        if let Some(value) = value {
                            match value {
                                BindingValue::Label(label) => match cells.as_deref() {
                                    Some(cells) => stack::slot_of(cells, label)
                                        .map(Loc::Stack)
                                        .map_err(|reason| {
                                            if planned
                                                .as_ref()
                                                .is_some_and(|set| !set.contains(&label))
                                            {
                                                "the value is on no planned stack"
                                            } else {
                                                reason
                                            }
                                        }),
                                    None => Err(stacks.missing[at].as_str()),
                                },
                                BindingValue::Constant(word) => resolve_constant_loc(
                                    repr,
                                    word,
                                    cells.is_none(),
                                    stacks.missing[at],
                                ),
                            }
                        } else if ops[at].tag().is_none() {
                            if ops[at].byte == JUMPDEST {
                                Err("a JUMPDEST between instructions, which has no label")
                            } else {
                                Err("code between instructions, which has no label")
                            }
                        } else {
                            Err("the value has no label")
                        }
                    } else {
                        Err("the type is not one word")
                    };
                    (id, loc)
                })
                .collect();
            let slots: Vec<(u32, Option<Loc>)> = located
                .iter()
                .map(|(id, loc)| (*id, loc.as_ref().ok().copied()))
                .collect();
            if let Some(missing) = &mut resources.missing {
                let ids: Vec<u32> = slots.iter().map(|&(id, _)| id).collect();
                for id in visible(&ids, |id| binders[id as usize].name.as_str()) {
                    let Some((_, Err(reason))) = located.iter().find(|(other, _)| *other == id)
                    else {
                        continue;
                    };
                    let binder = &binders[id as usize];
                    let binding = Binding {
                        identifier: binder.name.clone(),
                        declaration: locate(env, binder.declaration),
                    };
                    missing.push(Missing {
                        contract: String::new(),
                        pc,
                        binding: Some(binding),
                        reason,
                    });
                }
            }
            let index = *by_set.entry(slots.clone()).or_insert_with(|| {
                let ids: Vec<u32> = slots.iter().map(|&(id, _)| id).collect();
                let in_scope = visible(&ids, |id| binders[id as usize].name.as_str());
                let mut list: Vec<Variable> = fields
                    .iter()
                    .filter(|field| {
                        !in_scope
                            .iter()
                            .any(|&id| binders[id as usize].name == field.identifier)
                    })
                    .cloned()
                    .collect();
                for &id in &in_scope {
                    let slot = slots
                        .iter()
                        .find(|&&(candidate, _)| candidate == id)
                        .and_then(|&(_, slot)| slot);
                    let variable = variables.entry((id, slot)).or_insert_with(|| {
                        let binder = &binders[id as usize];
                        let width = reprs[id as usize].map_or(WORD_BYTES, ValueRepr::width);
                        Variable {
                            identifier: binder.name.clone(),
                            declaration: locate(env, binder.declaration),
                            ty: resources.types.describe(env, binder.ty),
                            pointer: slot.map(|loc| match loc {
                                Loc::Stack(slot) => Pointer::Stack {
                                    slot,
                                    bytes: (width < WORD_BYTES).then_some(ByteRange {
                                        offset: WORD_BYTES - width,
                                        length: width,
                                    }),
                                },
                                Loc::Virtual(word) => Pointer::Virtual {
                                    bytes: word[usize::from(WORD_BYTES - width)..].to_vec(),
                                },
                            }),
                        }
                    });
                    list.push(variable.clone());
                }
                lists.push(list);
                lists.len() as u32 - 1
            });
            (pc, index)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use solcore_test_utils::run_in_large_stack;

    use super::*;
    use crate::{Frame, PcDebug};

    /// An IR instruction `inst` of block `block`, with the bindings before and
    /// after it, over the code bytes `start..end`.
    fn tagged(
        (start, end): (u32, u32),
        block: u32,
        (inst, before, after, frame): (u32, &[u32], &[u32], Frame),
    ) -> PcRange {
        PcRange {
            start,
            end,
            origin: Ok("s 0 1 memory:///x.sol".to_owned()),
            debug: PcDebug {
                func: "f".to_owned(),
                block,
                unit: None,
                machine_inst: None,
                tag: Some(LocalsTag {
                    inst,
                    before: before.to_vec(),
                    after: after.to_vec(),
                    before_values: vec![None; before.len()],
                    after_values: vec![None; after.len()],
                    frame,
                }),
                is_return: false,
                is_revert: false,
            },
        }
    }

    /// Code that Sonatina placed without an instruction.
    fn glue((start, end): (u32, u32), block: u32) -> PcRange {
        PcRange {
            start,
            end,
            origin: Err("label_or_fixup_only"),
            debug: PcDebug {
                func: "f".to_owned(),
                block,
                unit: None,
                machine_inst: None,
                tag: None,
                is_return: false,
                is_revert: false,
            },
        }
    }

    fn section(code: &[u8], map: Vec<PcRange>) -> CompiledSection {
        CompiledSection {
            bytes: code.to_vec(),
            code_len: Some(code.len() as u32),
            map,
            stack_plans: Vec::new(),
            functions: Vec::new(),
        }
    }

    /// The bindings after each opcode, by the opcode's offset.
    fn after(code: &[u8], map: Vec<PcRange>) -> Vec<(u32, Option<Vec<u32>>)> {
        let section = section(code, map);
        let ops = opcodes(code, &section);
        let verified = vec![false; ops.len()];
        bindings_after(&ops, &verified, &|_, _| true)
            .into_iter()
            .map(|(pc, set)| {
                (
                    pc,
                    set.map(|set| set.into_iter().map(|(id, _)| id).collect()),
                )
            })
            .collect()
    }

    #[test]
    fn a_tag_survives_encoding() {
        let mut five = [0u8; 32];
        five[31] = 5;
        let max = [0xff; 32];
        for tag in [
            LocalsTag {
                inst: 12,
                before: vec![],
                after: vec![3],
                before_values: vec![],
                after_values: vec![Some(BindingValue::Label(41))],
                frame: Frame::Plain,
            },
            LocalsTag {
                inst: 0,
                before: vec![0, 4, 9],
                after: vec![0, 4, 9, 10],
                before_values: vec![
                    None,
                    Some(BindingValue::Label(7)),
                    Some(BindingValue::Constant([0u8; 32])),
                ],
                after_values: vec![
                    Some(BindingValue::Constant(five)),
                    Some(BindingValue::Label(7)),
                    Some(BindingValue::Constant(max)),
                    Some(BindingValue::Label(8)),
                ],
                frame: Frame::Call,
            },
            LocalsTag {
                inst: 7,
                before: vec![1],
                after: vec![],
                before_values: vec![None],
                after_values: vec![],
                frame: Frame::Jump,
            },
        ] {
            assert_eq!(LocalsTag::parse(&tag.encode()), Ok(tag));
        }
        assert!(LocalsTag::parse("1:2:3").is_err());
        assert!(LocalsTag::parse("1:2:3:x").is_err());
        assert!(LocalsTag::parse("1:a:3:p").is_err());
        assert!(LocalsTag::parse("1:2:3:p:4").is_err());
        assert!(LocalsTag::parse("1:2=:3:p").is_err());
        assert!(LocalsTag::parse("1:2=zz:3:p").is_err());
    }

    #[test]
    fn the_innermost_binding_of_a_name_is_in_scope() {
        let names = ["total", "bonus", "total", "x"];
        let name = |id: u32| names[id as usize];
        assert_eq!(visible(&[0, 1], name), [0, 1]);
        // The second `total` shadows the first, which no longer counts, and the
        // others keep the order in which they were bound.
        assert_eq!(visible(&[0, 1, 2, 3], name), [1, 2, 3]);
        assert_eq!(visible(&[], name), Vec::<u32>::new());
    }

    #[test]
    fn the_opcode_that_completes_an_instruction_lists_what_holds_after_it() {
        // PUSH1 1, DUP1, ADD (one IR instruction that completes a `let`), then
        // the next instruction's PUSH0.
        let code = [0x60, 0x01, 0x80, 0x01, 0x5f];
        let plain = (7, &[1][..], &[1, 2][..], Frame::Plain);
        let map = vec![
            tagged((0, 2), 0, plain),
            tagged((2, 3), 0, plain),
            tagged((3, 4), 0, plain),
            tagged((4, 5), 0, (8, &[1, 2], &[1, 2], Frame::Plain)),
        ];
        assert_eq!(
            after(&code, map),
            [
                (0, Some(vec![1])),
                (2, Some(vec![1])),
                (3, Some(vec![1, 2])),
                (4, Some(vec![1, 2])),
            ]
        );
    }

    #[test]
    fn a_jump_out_of_the_frame_says_nothing_about_the_bindings() {
        // PUSH2 callee, JUMP, JUMPDEST: a call. Then a return's SWAP1, JUMP.
        let code = [0x61, 0x00, 0x09, 0x56, 0x5b, 0x90, 0x56];
        let call = (3, &[1][..], &[1, 2][..], Frame::Call);
        let ret = (4, &[1, 2][..], &[1, 2][..], Frame::Return);
        let map = vec![
            tagged((0, 3), 0, call),
            tagged((3, 4), 0, call),
            tagged((4, 5), 0, call),
            tagged((5, 6), 0, ret),
            tagged((6, 7), 0, ret),
        ];
        assert_eq!(
            after(&code, map),
            [
                (0, Some(vec![1])),
                (3, None),
                (4, Some(vec![1, 2])),
                (5, Some(vec![1, 2])),
                (6, None),
            ]
        );
        // A `break` or `continue` leaves scopes: the same for its jump.
        let leave = (5, &[1, 2][..], &[1, 2][..], Frame::Jump);
        let map = vec![tagged((0, 3), 0, leave), tagged((3, 4), 0, leave)];
        assert_eq!(after(&code[..4], map), [(0, Some(vec![1, 2])), (3, None)]);
        // So does a plain jump, the end of a branch: its target may be past the
        // end of the scope that the statement's list holds. A conditional jump
        // (`PUSH2 target, JUMPI`) is the same.
        let join = (6, &[1][..], &[1][..], Frame::Plain);
        let map = vec![tagged((0, 3), 0, join), tagged((3, 4), 0, join)];
        assert_eq!(after(&code[..4], map), [(0, Some(vec![1])), (3, None)]);
        let branch = [0x61, 0x00, 0x09, 0x57];
        let map = vec![tagged((0, 3), 0, join), tagged((3, 4), 0, join)];
        assert_eq!(after(&branch, map), [(0, Some(vec![1])), (3, None)]);
    }

    #[test]
    fn code_without_an_instruction_takes_the_state_around_it() {
        // PUSH1 1 (block 0), then glue in block 0, then the glue that opens
        // block 1 (a label), the first instruction of block 1, and a jump that
        // no instruction made.
        let code = [0x60, 0x01, 0x5f, 0x5b, 0x5f, 0x56];
        let map = vec![
            tagged((0, 2), 0, (1, &[1], &[1, 2], Frame::Plain)),
            glue((2, 3), 0),
            glue((3, 4), 1),
            tagged((4, 5), 1, (2, &[1, 2], &[1, 2], Frame::Plain)),
            glue((5, 6), 1),
        ];
        assert_eq!(
            after(&code, map),
            [
                (0, Some(vec![1, 2])),
                // In the state the instruction before it left.
                (2, Some(vec![1, 2])),
                // First in its block: the state the block's first instruction
                // starts in.
                (3, Some(vec![1, 2])),
                (4, Some(vec![1, 2])),
                // Control goes elsewhere: not known.
                (5, None),
            ]
        );
        // Glue with no tagged opcode in its block has nothing to take.
        let map = vec![glue((0, 2), 0), glue((2, 3), 1)];
        assert_eq!(after(&code[..3], map), [(0, None), (2, None)]);
    }

    #[test]
    fn a_verified_block_head_jumpdest_keeps_the_next_instruction_before_labels() {
        // Block 1: JUMPDEST at 0, then PUSH0 at 1 (tagged with before=[1@42]).
        let code = [0x5b, 0x5f];
        let mut next = tagged((1, 2), 1, (2, &[1], &[1], Frame::Plain));
        next.debug.tag.as_mut().unwrap().before_values = vec![Some(BindingValue::Label(42))];
        let map = vec![glue((0, 1), 1), next];
        let section = section(&code, map);
        let ops = opcodes(&code, &section);
        // When verified, the block-head JUMPDEST keeps label 42.
        assert_eq!(
            bindings_after(&ops, &[true, false], &|_, _| true)[0],
            (0, Some(vec![(1, Some(BindingValue::Label(42)))]))
        );
        // When not verified, labels are stripped.
        assert_eq!(
            bindings_after(&ops, &[false, false], &|_, _| true)[0],
            (0, Some(vec![(1, None)]))
        );
    }

    #[test]
    fn last_opcode_before_inlined_code_drops_caller_bindings() {
        // Instruction 1 (PUSH1 1, ADD) belongs to caller (`x.sol`), followed
        // directly in the same block by instruction 2 (PUSH0) belonging to an
        // inlined callee (`other.sol`).
        let code = [0x60, 0x01, 0x01, 0x5f];
        let mut callee = tagged((3, 4), 0, (2, &[1], &[1], Frame::Plain));
        callee.origin = Ok("s 0 1 memory:///other.sol".to_owned());
        let map = vec![
            tagged((0, 2), 0, (1, &[1], &[1], Frame::Plain)),
            tagged((2, 3), 0, (1, &[1], &[1], Frame::Plain)),
            callee,
        ];
        let section = section(&code, map);
        let ops = opcodes(&code, &section);
        let verified = vec![false; ops.len()];
        let keep =
            |range: &PcRange, _id: u32| range.origin.as_deref() == Ok("s 0 1 memory:///x.sol");
        let res: Vec<_> = bindings_after(&ops, &verified, &keep)
            .into_iter()
            .map(|(pc, set)| {
                (
                    pc,
                    set.map(|s| s.into_iter().map(|(id, _)| id).collect::<Vec<_>>()),
                )
            })
            .collect();
        // Opcode 0 (non-last in caller) keeps binding 1; opcode 2 (last in
        // caller before entering callee) drops binding 1; opcode 3 (in callee)
        // drops binding 1.
        assert_eq!(
            res,
            [(0, Some(vec![1])), (2, Some(vec![])), (3, Some(vec![]))]
        );
    }

    #[test]
    fn last_opcode_before_cross_block_inlined_code_drops_caller_bindings() {
        // Block 0: caller instruction 1 (PUSH1 1, ADD) falls straight through
        // (elided JUMP) into Block 1: inlined callee instruction 2 (PUSH0).
        let code = [0x60, 0x01, 0x01, 0x5f];
        let mut callee = tagged((3, 4), 1, (2, &[1], &[1], Frame::Plain));
        callee.origin = Ok("s 0 1 memory:///other.sol".to_owned());
        let map = vec![
            tagged((0, 2), 0, (1, &[1], &[1], Frame::Plain)),
            tagged((2, 3), 0, (1, &[1], &[1], Frame::Plain)),
            callee,
        ];
        let section = section(&code, map);
        let ops = opcodes(&code, &section);
        let verified = vec![false; ops.len()];
        let keep =
            |range: &PcRange, _id: u32| range.origin.as_deref() == Ok("s 0 1 memory:///x.sol");
        let res: Vec<_> = bindings_after(&ops, &verified, &keep)
            .into_iter()
            .map(|(pc, set)| {
                (
                    pc,
                    set.map(|s| s.into_iter().map(|(id, _)| id).collect::<Vec<_>>()),
                )
            })
            .collect();
        assert_eq!(
            res,
            [(0, Some(vec![1])), (2, Some(vec![])), (3, Some(vec![]))]
        );
    }

    #[test]
    fn virtual_constant_refuses_split_runs_and_non_canonical_words() {
        let mut five = [0u8; 32];
        five[31] = 5;
        assert_eq!(
            resolve_constant_loc(
                ValueRepr::Unsigned(1),
                five,
                true,
                stack::StackMiss::SplitRuns
            ),
            Err(stack::StackMiss::SplitRuns.as_str())
        );
        assert_eq!(
            resolve_constant_loc(
                ValueRepr::Unsigned(1),
                five,
                true,
                stack::StackMiss::NoPlanRecord,
            ),
            Ok(Loc::Virtual(five))
        );

        let mut dirty_u8 = [0u8; 32];
        dirty_u8[30] = 1;
        dirty_u8[31] = 5;
        assert!(
            resolve_constant_loc(
                ValueRepr::Unsigned(1),
                dirty_u8,
                false,
                stack::StackMiss::NoPlanRecord,
            )
            .is_err()
        );

        let mut neg_five = [0xffu8; 32];
        neg_five[31] = 0xfb;
        assert_eq!(
            resolve_constant_loc(
                ValueRepr::Signed(1),
                neg_five,
                false,
                stack::StackMiss::NoPlanRecord,
            ),
            Ok(Loc::Virtual(neg_five))
        );

        let mut unextended_ff = [0u8; 32];
        unextended_ff[31] = 0xff;
        assert!(
            resolve_constant_loc(
                ValueRepr::Signed(1),
                unextended_ff,
                false,
                stack::StackMiss::NoPlanRecord,
            )
            .is_err()
        );

        let mut bad_bool = [0u8; 32];
        bad_bool[31] = 2;
        assert!(
            resolve_constant_loc(
                ValueRepr::Bool,
                bad_bool,
                false,
                stack::StackMiss::NoPlanRecord,
            )
            .is_err()
        );
        let mut true_bool = [0u8; 32];
        true_bool[31] = 1;
        assert_eq!(
            resolve_constant_loc(
                ValueRepr::Bool,
                true_bool,
                false,
                stack::StackMiss::NoPlanRecord,
            ),
            Ok(Loc::Virtual(true_bool))
        );
    }

    /// One opcode of the runtime of a compiled fixture: what it is, the range of
    /// the fixture's text it was made from, and what it lists.
    struct Listed {
        byte: u8,
        origin: Option<(usize, usize)>,
        /// The parameters and locals, which have a declaration.
        locals: Vec<String>,
        /// Every listed identifier: the contract's fields, then the locals.
        variables: Vec<String>,
    }

    /// The fixture `scopes` compiled at O0 with debug information: its text,
    /// the identifiers of the contract's fields, and what each opcode of the
    /// runtime lists.
    fn scopes() -> (String, Vec<String>, Vec<Listed>) {
        use hull::origin::SourceTable;

        use super::super::{storage, test_support::lower_case};
        use crate::{CompileOptions, OptLevel, compile_hull_program};

        let (db, _, program) = lower_case("scopes");
        let table = SourceTable::from_program(db, &program);
        let env = Env {
            db,
            sources: &table,
        };
        let options = CompileOptions {
            opt_level: OptLevel::O0,
            debug_info: true,
        };
        let objects = compile_hull_program(db, &program, options).expect("compilation succeeds");
        let object = objects
            .iter()
            .find(|object| object.contract == "Scopes")
            .expect("the contract");
        let section = object.runtime.as_ref().expect("a runtime");
        let code = &section.bytes[..section.code_len.expect("a code length") as usize];

        let mut resources = Resources::new();
        let facts = &program.debug.contracts["Scopes"];
        let fields = storage::fields(&env, &mut resources, "Scopes", facts);
        let mut lists = vec![fields.per_instruction.clone()];
        let at = per_opcode(
            &env,
            &mut resources,
            &program.debug.binders,
            code,
            section,
            &mut lists,
            0,
        );

        let repo = solcore_test_utils::repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(repo.join("tests/ethdebug/scopes/main.sol"))
            .expect("the fixture");
        let ops = at
            .into_iter()
            .map(|(pc, list)| {
                let range = section
                    .map
                    .iter()
                    .find(|range| range.start <= pc && pc < range.end)
                    .expect("a range");
                let origin = range
                    .origin
                    .as_ref()
                    .ok()
                    .and_then(|stamp| ResolvedOrigin::parse(stamp).ok())
                    .filter(|origin| {
                        origin.generated.is_none() && origin.url.ends_with("/scopes/main.sol")
                    })
                    .map(|origin| (origin.start as usize, origin.end as usize));
                let list = &lists[list as usize];
                Listed {
                    byte: code[pc as usize],
                    origin,
                    locals: list
                        .iter()
                        .filter(|variable| variable.declaration.is_some())
                        .map(|variable| variable.identifier.clone())
                        .collect(),
                    variables: list
                        .iter()
                        .map(|variable| variable.identifier.clone())
                        .collect(),
                }
            })
            .collect();
        let fields = fields
            .per_instruction
            .iter()
            .map(|field| field.identifier.clone())
            .collect();
        (text, fields, ops)
    }

    #[test]
    fn the_stack_plan_is_usable_for_instructions_of_a_compiled_fixture_and_not_for_all() {
        use super::super::test_support::lower_case;
        use crate::{CompileOptions, OptLevel, compile_hull_program};

        run_in_large_stack(|| {
            let (db, _, program) = lower_case("scopes");
            let options = CompileOptions {
                opt_level: OptLevel::O0,
                debug_info: true,
            };
            let objects =
                compile_hull_program(db, &program, options).expect("compilation succeeds");
            let object = objects
                .iter()
                .find(|object| object.contract == "Scopes")
                .expect("the contract");
            let section = object.runtime.as_ref().expect("a runtime");
            assert!(
                !section.stack_plans.is_empty(),
                "O0 with debug info exports plans"
            );
            let code = &section.bytes[..section.code_len.expect("a code length") as usize];
            let ops = opcodes(code, section);
            let stacks = stack::stacks_after(
                &ops.iter()
                    .map(|op| stack::Opcode {
                        byte: op.byte,
                        range: op.range,
                    })
                    .collect::<Vec<_>>(),
                section,
            );
            println!(
                "scopes: {} of {} instructions have a usable stack plan",
                stacks.usable, stacks.instructions
            );
            for (reason, count) in &stacks.refused {
                println!("scopes: {count} instructions have none: {reason}");
            }
            assert_eq!(
                stacks.usable + stacks.refused.values().sum::<usize>(),
                stacks.instructions
            );
            // Branches and returns end a block and have none, so not all do.
            assert!(0 < stacks.usable && stacks.usable < stacks.instructions);
        });
    }

    /// The byte range of `text` from the start of `from` to the start of `to`.
    fn between(text: &str, from: &str, to: &str) -> (usize, usize) {
        let start = text.find(from).unwrap_or_else(|| panic!("`{from}`"));
        let end = start + text[start..].find(to).unwrap_or_else(|| panic!("`{to}`"));
        (start, end)
    }

    /// The opcodes made from statements inside `range`.
    fn within(ops: &[Listed], (start, end): (usize, usize)) -> Vec<&Listed> {
        ops.iter()
            .filter(|op| op.origin.is_some_and(|(a, b)| start <= a && b <= end))
            .collect()
    }

    #[test]
    fn no_jump_lists_a_local_and_every_jump_lists_the_fields() {
        run_in_large_stack(|| {
            let (text, fields, ops) = scopes();
            // The jumps that leave a loop or a block are made by statements of
            // the fixture; the dispatcher and the helpers have jumps of their own.
            let own = within(&ops, (0, text.len()));
            assert!(own.iter().any(|op| op.byte == JUMP));
            assert!(own.iter().any(|op| op.byte == JUMPI));
            for op in ops.iter().filter(|op| matches!(op.byte, JUMP | JUMPI)) {
                // A jump lists the fields of the contract and no local, wherever
                // it leaves to.
                assert_eq!(op.locals, Vec::<String>::new());
                assert_eq!(op.variables, fields);
            }
        });
    }

    #[test]
    fn a_loop_variable_is_not_listed_after_its_loop() {
        run_in_large_stack(|| {
            let (text, _, ops) = scopes();
            let function = between(&text, "function loop_sum", "function block_sum");
            let in_loop = between(&text, "for (let i", "let after_loop");
            let inside = within(&ops, in_loop);
            assert!(
                inside
                    .iter()
                    .any(|op| op.locals.iter().any(|name| name == "i")),
                "the loop's own code lists `i`"
            );
            // The branches that leave the loop (its test, the `break`) are made by
            // statements inside it and list no local.
            let leaving: Vec<_> = inside
                .iter()
                .filter(|op| matches!(op.byte, JUMP | JUMPI))
                .collect();
            assert!(leaving.len() >= 2, "{} jumps", leaving.len());
            for op in leaving {
                assert_eq!(op.locals, Vec::<String>::new());
            }
            let after = within(&ops, (in_loop.1, function.1));
            assert!(!after.is_empty());
            for op in after {
                assert!(!op.locals.iter().any(|name| name == "i"), "{:?}", op.locals);
            }
        });
    }

    #[test]
    fn a_block_variable_is_not_listed_after_its_block() {
        run_in_large_stack(|| {
            let (text, _, ops) = scopes();
            let function = between(&text, "function block_sum", "function captured");
            let block = between(&text, "if (n == uint256(1))", "let after_block");
            let inside = within(&ops, block);
            assert!(
                inside
                    .iter()
                    .any(|op| op.locals.iter().any(|name| name == "inner")),
                "the block's own code lists `inner`"
            );
            // The branch that leaves the block is made by the `if` around it.
            let leaving: Vec<_> = inside
                .iter()
                .filter(|op| matches!(op.byte, JUMP | JUMPI))
                .collect();
            assert!(!leaving.is_empty());
            for op in leaving {
                assert_eq!(op.locals, Vec::<String>::new());
            }
            let after = within(&ops, (block.1, function.1));
            assert!(!after.is_empty());
            for op in after {
                assert!(
                    !op.locals.iter().any(|name| name == "inner"),
                    "{:?}",
                    op.locals
                );
            }
        });
    }

    #[test]
    fn a_lambda_lists_its_parameter_and_not_a_variable_it_captures() {
        run_in_large_stack(|| {
            let (text, _, ops) = scopes();
            // The first use of `base` in the lambda is in code that compile-time
            // evaluation removes, so the captured parameter that lifting made
            // must be recognized by what it is and not by where its first use is.
            let lambda = between(&text, "lam (v", "return f(");
            let body = within(&ops, lambda);
            assert!(!body.is_empty());
            let listed: BTreeSet<&str> = body
                .iter()
                .flat_map(|op| op.locals.iter().map(String::as_str))
                .collect();
            assert_eq!(listed, BTreeSet::from(["v"]));
        });
    }
}
