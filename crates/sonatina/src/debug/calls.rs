//! Where functions are entered and left, for the `invoke`, `return` and
//! `revert` contexts.
//!
//! The backend emits an internal call as: a `PUSH` of the return address (the
//! `JUMPDEST` that follows the call's `JUMP`), the arguments, a `PUSH` of the
//! callee's entry and a `JUMP`. The entry is the `JUMPDEST` that starts the
//! callee's entry block. A call of a function that never returns pushes no
//! return address, and an `INVALID` follows its `JUMP`. A return is the `JUMP`
//! that the callee's `return` instruction ends in. An instruction's context holds after it has run (see
//! `ethdebug`), so the context that says "the function was entered" is written
//! on the `JUMP` of the caller, after which the callee runs, and again on the
//! callee's entry `JUMPDEST`, where that `JUMP` has landed. A reader that applies
//! the context of each instruction that ran treats the two, on consecutive
//! steps, as one entry, as the format's reference compiler writes them and its
//! viewer reads them. The context that says "the function returned" is written
//! on the callee's `JUMP`, after which the caller runs, and the context that says
//! "the function reverted" on the `REVERT`.
//!
//! A function is described all or nothing: it gets its `invoke` only when
//! everything that closes the frame it opens is known. That takes
//!
//! - the byte map to place the function's entry block at the first opcode of its
//!   code, and that opcode to be a `JUMPDEST`;
//! - the last opcode of every `return` instruction of the function, as Sonatina
//!   attributes the opcodes of an instruction, to be a `JUMP`, and that of every
//!   revert to be a `REVERT`;
//! - no jump to the entry that is not a call. A branch to the entry (a loop that
//!   ran back to it) would land on the `JUMPDEST` and open a frame again, because
//!   the context cannot tell the branch from a call. A function that is
//!   referred to that way has no contexts, and its code runs in the frame of the
//!   function that called it.
//!
//! The byte map marks returns and reverts only at `OptLevel::O0`, and the
//! functions of a section are empty above it, so nothing is described there. The
//! entry code of a section is entered by the EVM, not by a call, and has no
//! contexts.

use std::collections::{HashMap, HashSet};

use ethdebug::{Call, Function};

use crate::{CompiledSection, FunctionKind, PcRange};

const PUSH0: u8 = 0x5f;
const JUMP: u8 = 0x56;
const JUMPI: u8 = 0x57;
const JUMPDEST: u8 = 0x5b;
const REVERT: u8 = 0xfd;
const INVALID: u8 = 0xfe;

/// The functions and call events of one section.
pub(super) struct Calls {
    pub functions: Vec<Function>,
    pub calls_at: Vec<(u32, Call)>,
}

/// An opcode of the code region and the bytes of its immediate.
struct Opcode {
    offset: u32,
    byte: u8,
    /// The value pushed by a `PUSH0` to `PUSH4`.
    pushed: Option<u32>,
}

fn opcodes(code: &[u8]) -> Vec<Opcode> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < code.len() {
        let byte = code[at];
        let size = if (0x60..=0x7f).contains(&byte) {
            usize::from(byte - 0x5f)
        } else {
            0
        };
        let pushed = if byte == PUSH0 {
            Some(0)
        } else {
            (1..=4).contains(&size).then(|| {
                code[(at + 1).min(code.len())..(at + 1 + size).min(code.len())]
                    .iter()
                    .fold(0u32, |value, byte| (value << 8) | u32::from(*byte))
            })
        };
        found.push(Opcode {
            offset: at as u32,
            byte,
            pushed,
        });
        at += 1 + size;
    }
    found
}

/// The call events of `section`, whose code region is `code`.
pub(super) fn calls(
    source_id: &dyn Fn(&str) -> Option<u32>,
    section: &CompiledSection,
    code: &[u8],
) -> Result<Calls, String> {
    let mut functions = Vec::new();
    let mut by_symbol = HashMap::new();
    for info in &section.functions {
        if info.kind != FunctionKind::Called {
            continue;
        }
        let declaration = match &info.definition {
            // The range of a generated function is the declaration that the
            // compiler made it for, not a declaration of the function.
            Some(origin) if origin.generated.is_none() => {
                let source = source_id(&origin.url).ok_or_else(|| {
                    format!(
                        "function `{}` is defined in `{}`, which is not a source of the program",
                        info.symbol, origin.url
                    )
                })?;
                Some((source, origin.start, origin.end - origin.start))
            }
            _ => None,
        };
        by_symbol.insert(info.symbol.as_str(), functions.len());
        // A function names itself by its identifier or its declaration. One that
        // has neither is named by its compiled name, so that a debugger never
        // meets a nameless function.
        let identifier = info.identifier.clone().filter(|name| !name.is_empty());
        let identifier = identifier.or_else(|| declaration.is_none().then(|| info.symbol.clone()));
        functions.push(Function {
            identifier,
            declaration,
            // The symbol of the IR function is unique in the program.
            activation: info.symbol.clone(),
        });
    }

    let opcodes = opcodes(code);
    let opcode_at = |offset: u32| {
        opcodes
            .binary_search_by_key(&offset, |opcode| opcode.offset)
            .ok()
    };
    let range_at = |offset: u32| {
        let at = section.map.partition_point(|range| range.end <= offset);
        section.map.get(at).filter(|range| range.start <= offset)
    };

    // The entry of each function: the first opcode of its code, which must be
    // the start of its entry block and a `JUMPDEST` that is an opcode, not a
    // byte of an immediate.
    let mut first: HashMap<&str, &PcRange> = HashMap::new();
    for range in &section.map {
        first.entry(range.debug.func.as_str()).or_insert(range);
    }
    let mut entry: Vec<Option<u32>> = vec![None; functions.len()];
    for info in &section.functions {
        let Some(&function) = by_symbol.get(info.symbol.as_str()) else {
            continue;
        };
        if let Some(range) = first.get(info.symbol.as_str())
            && info.entry_block == Some(range.debug.block)
            && code.get(range.start as usize) == Some(&JUMPDEST)
            && opcode_at(range.start).is_some()
        {
            entry[function] = Some(range.start);
        }
    }

    // A jump to an entry is a call only when it is followed by the call's own
    // `JUMPDEST`, which the opcodes of one machine instruction (of one unit: the
    // number of a machine instruction means something only with its unit) make,
    // or by the `INVALID` that the backend places after the call of a function
    // that never returns (no return address is pushed for it, so nothing
    // resumes). That `INVALID` is the `unreachable` that ends the IR block of the
    // call, so it is in the block of the `JUMP`; an `INVALID` that begins another
    // block does not make the jump a call.
    //
    // The backend writes every jump to a block or a function as a `PUSH` of the
    // label directly followed by the `JUMP` or `JUMPI`, so the pair is what is
    // looked for. A `PUSH` whose value equals an entry for another reason (a
    // constant) is no reference to it, so the pushes that are not followed by a
    // jump are not counted.
    let function_at: HashMap<u32, usize> = entry
        .iter()
        .enumerate()
        .filter_map(|(function, offset)| offset.map(|offset| (offset, function)))
        .collect();
    let mut refused = HashSet::new();
    // The `JUMP` of each call, and the function it calls.
    let mut call_jumps: Vec<(u32, usize)> = Vec::new();
    for (at, opcode) in opcodes.iter().enumerate() {
        let (Some(target), Some(jump)) = (opcode.pushed, opcodes.get(at + 1)) else {
            continue;
        };
        let Some(&function) = function_at.get(&target) else {
            continue;
        };
        if jump.byte != JUMP && jump.byte != JUMPI {
            continue;
        }
        let machine = |offset| {
            range_at(offset).and_then(|range| {
                range
                    .debug
                    .machine_inst
                    .map(|inst| (range.debug.unit, inst))
            })
        };
        let block =
            |offset| range_at(offset).map(|range| (range.debug.func.as_str(), range.debug.block));
        let resumes = opcodes.get(at + 2).is_some_and(|resume| {
            resume.byte == JUMPDEST
                && machine(jump.offset).is_some()
                && machine(jump.offset) == machine(resume.offset)
        });
        let never_returns = opcodes.get(at + 2).is_some_and(|after| {
            after.byte == INVALID
                && block(jump.offset).is_some()
                && block(jump.offset) == block(after.offset)
        });
        let call = jump.byte == JUMP && (resumes || never_returns);
        if call {
            call_jumps.push((jump.offset, function));
        } else {
            refused.insert(function);
        }
    }

    // The opcodes of an instruction that returns or reverts are several ranges
    // that follow one another (the loads of the results, the stack cleanup, the
    // `JUMP` or the `REVERT`), all marked. A run of marked ranges of one function
    // ends in the `JUMP` of a return or the `REVERT` of a revert.
    let mut runs: Vec<(usize, bool, u32, u32)> = Vec::new();
    let mut open: Option<(usize, bool, u32, u32)> = None;
    for range in &section.map {
        let role = if range.debug.is_return {
            Some(true)
        } else if range.debug.is_revert {
            Some(false)
        } else {
            None
        };
        let function = by_symbol.get(range.debug.func.as_str()).copied();
        match (function, role) {
            (Some(function), Some(returns)) => match &mut open {
                Some((open_function, open_returns, _, end))
                    if *open_function == function && *open_returns == returns =>
                {
                    *end = range.end;
                }
                _ => {
                    runs.extend(open.take());
                    open = Some((function, returns, range.start, range.end));
                }
            },
            _ => runs.extend(open.take()),
        }
    }
    runs.extend(open.take());
    let mut exits: Vec<(u32, usize, bool)> = Vec::new();
    for (function, returns, start, end) in runs {
        let first = opcodes.partition_point(|opcode| opcode.offset < start);
        let past = opcodes.partition_point(|opcode| opcode.offset < end);
        let run = &opcodes[first..past];
        let wanted = if returns { JUMP } else { REVERT };
        // Each `JUMP` of a return run returns, and each `REVERT` of a revert run
        // reverts.
        exits.extend(
            run.iter()
                .filter(|opcode| opcode.byte == wanted)
                .map(|opcode| (opcode.offset, function, returns)),
        );
        // A return that does not end in a jump, or a revert that does not end in
        // a `REVERT`, cannot be described.
        if run.last().is_none_or(|opcode| opcode.byte != wanted) {
            refused.insert(function);
        }
    }

    let described = |function: usize| entry[function].is_some() && !refused.contains(&function);
    let mut calls_at = Vec::new();
    for (function, offset) in entry.iter().enumerate() {
        if let Some(offset) = offset
            && described(function)
        {
            calls_at.push((*offset, Call::Invoke(function as u32)));
        }
    }
    // The `JUMP` that makes a call opens the frame of the callee, as the `JUMPDEST`
    // it lands on does (the format's reference viewer joins the two into one
    // frame): a debugger that applies the context of each instruction that ran
    // then has the callee on its stack from the first step in the callee, and the
    // `JUMPDEST` carries the same call for a reader that looks at the entry alone.
    for (offset, function) in call_jumps {
        if described(function) {
            calls_at.push((offset, Call::Invoke(function as u32)));
        }
    }
    for (offset, function, returns) in exits {
        if described(function) {
            calls_at.push((
                offset,
                if returns {
                    Call::Return(function as u32)
                } else {
                    Call::Revert(function as u32)
                },
            ));
        }
    }
    calls_at.sort_by_key(|(offset, _)| *offset);
    Ok(Calls {
        functions,
        calls_at,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FunctionInfo, PcDebug};

    const PUSH1: u8 = 0x60;
    const SWAP1: u8 = 0x90;

    /// A range of function `func`, block `block` and machine instruction
    /// `machine`.
    fn range(
        (start, end): (u32, u32),
        func: &str,
        block: u32,
        machine: Option<u32>,
        role: &str,
    ) -> PcRange {
        PcRange {
            start,
            end,
            origin: Err("synthetic"),
            debug: PcDebug {
                func: func.to_owned(),
                block,
                unit: None,
                machine_inst: machine,
                tag: None,
                is_return: role == "return",
                is_revert: role == "revert",
            },
        }
    }

    fn info(symbol: &str, entry_block: u32) -> FunctionInfo {
        FunctionInfo {
            symbol: symbol.to_owned(),
            kind: FunctionKind::Called,
            identifier: Some(symbol.to_owned()),
            definition: None,
            entry_block: Some(entry_block),
        }
    }

    fn described(code: &[u8], map: Vec<PcRange>, functions: Vec<FunctionInfo>) -> Vec<(u32, Call)> {
        let section = CompiledSection {
            bytes: code.to_vec(),
            code_len: Some(code.len() as u32),
            map,
            stack_plans: Vec::new(),
            functions,
        };
        calls(&|_| None, &section, code).expect("calls").calls_at
    }

    /// `f` calls `g` and returns, and `g` reverts. With `split`, each opcode of
    /// the return (a `SWAP1` and the `JUMP`) and of the revert (two `PUSH0` and
    /// the `REVERT`) has a range of its own, as Sonatina makes them; otherwise
    /// the opcodes of each are one range.
    fn call_and_return(split: bool) -> (Vec<u8>, Vec<PcRange>) {
        let code = vec![
            JUMPDEST, PUSH1, 6, PUSH1, 9, JUMP, JUMPDEST, SWAP1, JUMP, JUMPDEST, PUSH0, PUSH0,
            REVERT,
        ];
        let mut map = vec![
            range((0, 1), "f", 0, None, ""),
            range((1, 3), "f", 0, Some(1), ""),
            range((3, 5), "f", 0, Some(1), ""),
            range((5, 6), "f", 0, Some(1), ""),
            range((6, 7), "f", 0, Some(1), ""),
        ];
        let exits: &[(u32, u32, &str, u32)] = if split {
            &[
                (7, 8, "f", 2),
                (8, 9, "f", 2),
                (9, 10, "g", 0),
                (10, 11, "g", 3),
                (11, 12, "g", 3),
                (12, 13, "g", 3),
            ]
        } else {
            &[(7, 9, "f", 2), (9, 10, "g", 0), (10, 13, "g", 3)]
        };
        for &(start, end, func, machine) in exits {
            let entry = machine == 0;
            let role = match (func, entry) {
                (_, true) => "",
                ("f", _) => "return",
                _ => "revert",
            };
            map.push(range(
                (start, end),
                func,
                0,
                (!entry).then_some(machine),
                role,
            ));
        }
        (code, map)
    }

    #[test]
    fn a_function_has_an_invoke_at_its_entry_and_at_the_jump_that_calls_it_a_return_at_its_last_opcode_and_a_revert_at_the_revert()
     {
        for split in [false, true] {
            let (code, map) = call_and_return(split);
            let at = described(&code, map, vec![info("f", 0), info("g", 0)]);
            // The context is on the `JUMP` and on the `REVERT`, the last opcode of
            // the instruction, whether it is one range or several.
            assert_eq!(
                at,
                vec![
                    (0, Call::Invoke(0)),
                    (5, Call::Invoke(1)),
                    (8, Call::Return(0)),
                    (9, Call::Invoke(1)),
                    (12, Call::Revert(1)),
                ],
                "split: {split}"
            );
        }
    }

    #[test]
    fn a_function_whose_first_code_is_not_its_entry_block_is_not_described() {
        let (code, map) = call_and_return(true);
        // The IR says that `g` is entered at block 4, but its first range is of
        // block 0.
        let at = described(&code, map, vec![info("f", 0), info("g", 4)]);
        assert_eq!(
            at,
            vec![(0, Call::Invoke(0)), (8, Call::Return(0))],
            "g has neither an invoke nor a revert"
        );
    }

    #[test]
    fn a_function_that_a_branch_jumps_back_to_is_not_described() {
        // `h` loops back to its own entry with a jump that is no call: the
        // `JUMPDEST` after the `JUMP` is a block's, with no machine instruction.
        let code = vec![JUMPDEST, PUSH1, 0, JUMP, JUMPDEST, SWAP1, JUMP];
        let map = vec![
            range((0, 1), "h", 0, None, ""),
            range((1, 3), "h", 0, Some(1), ""),
            range((3, 4), "h", 0, Some(1), ""),
            range((4, 5), "h", 1, None, ""),
            range((5, 7), "h", 1, Some(2), "return"),
        ];
        assert_eq!(described(&code, map, vec![info("h", 0)]), vec![]);
    }

    #[test]
    fn a_function_whose_return_does_not_end_in_a_jump_is_not_described() {
        let code = vec![JUMPDEST, SWAP1, SWAP1];
        let map = vec![
            range((0, 1), "h", 0, None, ""),
            range((1, 3), "h", 0, Some(1), "return"),
        ];
        assert_eq!(described(&code, map, vec![info("h", 0)]), vec![]);
    }

    /// The range, in the unit `unit`.
    fn in_unit(mut range: PcRange, unit: u32) -> PcRange {
        range.debug.unit = Some(unit);
        range
    }

    #[test]
    fn a_push0_jump_to_an_entry_is_a_jump_that_is_no_call() {
        // The entry is at offset 0, which a `PUSH0` reaches.
        let code = vec![JUMPDEST, PUSH0, JUMP, JUMPDEST, SWAP1, JUMP];
        let map = vec![
            range((0, 1), "h", 0, None, ""),
            range((1, 2), "h", 0, Some(1), ""),
            range((2, 3), "h", 0, Some(1), ""),
            range((3, 4), "h", 1, None, ""),
            range((4, 6), "h", 1, Some(2), "return"),
        ];
        assert_eq!(described(&code, map, vec![info("h", 0)]), vec![]);
    }

    #[test]
    fn a_jump_is_a_call_only_when_the_jumpdest_after_it_is_of_the_same_unit() {
        // `f` calls `g`: the `JUMPDEST` after the `JUMP` has the machine
        // instruction of the `JUMP`, in the same unit or in another one.
        for (resume_unit, call) in [(1, true), (2, false)] {
            let code = vec![
                JUMPDEST, PUSH1, 6, PUSH1, 9, JUMP, JUMPDEST, SWAP1, JUMP, JUMPDEST, SWAP1, JUMP,
            ];
            let map = vec![
                in_unit(range((0, 1), "f", 0, None, ""), 1),
                in_unit(range((1, 3), "f", 0, Some(1), ""), 1),
                in_unit(range((3, 5), "f", 0, Some(1), ""), 1),
                in_unit(range((5, 6), "f", 0, Some(1), ""), 1),
                in_unit(range((6, 7), "f", 0, Some(1), ""), resume_unit),
                in_unit(range((7, 9), "f", 0, Some(2), "return"), 1),
                in_unit(range((9, 10), "g", 0, None, ""), 2),
                in_unit(range((10, 12), "g", 0, Some(1), "return"), 2),
            ];
            let at = described(&code, map, vec![info("f", 0), info("g", 0)]);
            let invokes = at
                .iter()
                .filter(|(_, call)| matches!(call, Call::Invoke(_)))
                .count();
            assert_eq!(
                (invokes, at.contains(&(11, Call::Return(1)))),
                if call { (3, true) } else { (1, false) },
                "resume unit {resume_unit}: {at:?}"
            );
        }
    }

    #[test]
    fn a_function_that_never_returns_is_called_by_a_jump_that_an_invalid_of_its_block_follows() {
        // `f` calls `g`, which reverts and returns no address: the `INVALID` after
        // the `JUMP` ends the block of the call, or begins another block.
        for (block, call) in [(0, true), (1, false)] {
            let code = vec![
                JUMPDEST, PUSH1, 5, JUMP, INVALID, JUMPDEST, PUSH0, PUSH0, REVERT,
            ];
            let map = vec![
                range((0, 1), "f", 0, None, ""),
                range((1, 3), "f", 0, Some(1), ""),
                range((3, 4), "f", 0, Some(1), ""),
                range((4, 5), "f", block, Some(2), ""),
                range((5, 6), "g", 0, None, ""),
                range((6, 9), "g", 0, Some(1), "revert"),
            ];
            assert_eq!(
                described(&code, map, vec![info("f", 0), info("g", 0)]),
                if call {
                    vec![
                        (0, Call::Invoke(0)),
                        (3, Call::Invoke(1)),
                        (5, Call::Invoke(1)),
                        (8, Call::Revert(1)),
                    ]
                } else {
                    vec![(0, Call::Invoke(0))]
                },
                "the INVALID is in block {block}"
            );
        }
    }

    #[test]
    fn a_revert_run_is_held_to_what_a_return_run_is_held_to() {
        // Each `REVERT` of a run reverts.
        let code = vec![JUMPDEST, PUSH0, PUSH0, REVERT, REVERT];
        let map = vec![
            range((0, 1), "h", 0, None, ""),
            range((1, 5), "h", 0, Some(1), "revert"),
        ];
        assert_eq!(
            described(&code, map, vec![info("h", 0)]),
            vec![
                (0, Call::Invoke(0)),
                (3, Call::Revert(0)),
                (4, Call::Revert(0)),
            ]
        );
        // A run that does not end in `REVERT` leaves the function undescribed.
        let code = vec![JUMPDEST, PUSH0, PUSH0];
        let map = vec![
            range((0, 1), "h", 0, None, ""),
            range((1, 3), "h", 0, Some(1), "revert"),
        ];
        assert_eq!(described(&code, map, vec![info("h", 0)]), vec![]);
    }

    #[test]
    fn a_function_is_not_entered_at_a_byte_of_an_immediate() {
        // Offset 1 holds the byte of a `JUMPDEST`, as the immediate of a `PUSH1`.
        // Its return would be described with no invoke before it.
        let code = vec![PUSH1, JUMPDEST, SWAP1, JUMP];
        let map = vec![
            range((0, 1), "z", 0, Some(1), ""),
            range((1, 2), "h", 0, None, ""),
            range((2, 4), "h", 0, Some(2), "return"),
        ];
        assert_eq!(described(&code, map, vec![info("h", 0)]), vec![]);
    }

    #[test]
    fn nothing_is_described_for_a_section_without_a_table_of_functions() {
        // Above O0 the table is empty.
        let (code, map) = call_and_return(true);
        assert_eq!(described(&code, map, Vec::new()), vec![]);
    }

    /// Calls are described at O0 and not above it: the byte map marks returns
    /// only at O0, and an `invoke` with no `return` would leave every frame open.
    #[test]
    fn calls_are_described_at_o0_and_nowhere_above() {
        use crate::{CompileOptions, OptLevel, compile_hull_program};

        solcore_test_utils::run_in_large_stack(|| {
            let (db, _, program) = crate::debug::test_support::lower_case("calls");
            for (level, described) in [
                (OptLevel::O0, true),
                (OptLevel::O1, false),
                (OptLevel::Os, false),
                (OptLevel::O2, false),
            ] {
                let options = CompileOptions {
                    opt_level: level,
                    debug_info: true,
                };
                let objects = compile_hull_program(db, &program, options).expect("compiles");
                for object in &objects {
                    let sections = [Some(&object.init), object.runtime.as_ref()];
                    for section in sections.into_iter().flatten() {
                        let len = section.code_len.expect("a code length") as usize;
                        let found = calls(&|_| Some(0), section, &section.bytes[..len])
                            .expect("calls")
                            .calls_at;
                        assert_eq!(
                            !found.is_empty(),
                            described,
                            "{level:?}: {} events",
                            found.len()
                        );
                        assert_eq!(!section.functions.is_empty(), described, "{level:?}");
                    }
                }
            }
        });
    }
}
