//! The call stack that `--ethdebug` describes, checked against the raw trace of
//! execution.
//!
//! Each fixture is compiled with the driver, which writes the ETHDebug programs
//! a debugger reads. The code is deployed in revm and called, and an inspector
//! records the program counter and the operand stack before every executed
//! opcode. Nothing of the compiler's own tables is used: the real call stack is
//! derived from those steps and the bytes of the code alone.
//!
//! # The real call stack
//!
//! The backend emits an internal call as a `PUSH` of the return address (the
//! offset of a `JUMPDEST` that is placed right after the call's `JUMP`), the
//! arguments, a `PUSH` of the callee's entry and a `JUMP`. A call of a function
//! that never returns pushes no return address and has an `INVALID` after the
//! `JUMP`. A function ends with a `JUMP` to the return address, which is on top
//! of the stack then. So, in the steps of a run:
//!
//! - an executed `JUMP` at `pc` is a **call** when the opcode at `pc + 1` is a
//!   `JUMPDEST` and the word `pc + 1` is on the stack below the destination, or
//!   when the opcode at `pc + 1` is `INVALID`. The frame of the callee opens
//!   with the `JUMP`: when it has run, the program counter is at the callee's
//!   `JUMPDEST`;
//! - an executed `JUMP` is a **return** when its destination is the return
//!   address of the innermost open call. The frame closes with that `JUMP`;
//! - any other `JUMP` is a branch inside a function.
//!
//! A call that ends by `RETURN`, `STOP` or `REVERT` ends with its frames open:
//! the transaction is over and nothing returns.
//!
//! # What is checked
//!
//! A debugger keeps a call stack by applying the context of each instruction
//! that has run: an `invoke` pushes a function and a `return` pops it. After
//! every executed step, the stack that the contexts give is compared with the
//! real one:
//!
//! 1. an `invoke` is at the `JUMP` that makes a call and at the `JUMPDEST` that
//!    it lands on, and only there; a `return` is at the `JUMP` that closes a
//!    frame, and only there. The two `invoke`s of a call are one call, by the
//!    rule of the format's reference viewer (`buildCallStack` in
//!    `programs-react`): an `invoke` of the function on top of the stack, at the
//!    step after the one whose `invoke` opened that frame, is the same call and
//!    only roots the frame at its step;
//! 2. the stacks have the same frames, the entry of each frame being the offset
//!    of the `invoke` that is on a `JUMPDEST`;
//! 3. a `return` names the function on top of the stack, with the identifier,
//!    declaration and activation that its `invoke` had;
//! 4. a `revert` is on each executed `REVERT` inside a function, and only there,
//!    names the function on top, and leaves the stack as it was;
//! 5. an activation names one function: no two functions share it;
//! 6. each run ends in the `STOP`, `RETURN` or `REVERT` that the transaction
//!    ended in.
//!
//! The names are not taken on trust. For each call the test says which
//! functions are on the stack at selected points (the first step after which the
//! stack is exactly the list given), in which text of the source the call that
//! entered the top function was made, and which functions are on the stack when
//! the transaction ends. A declaration is also required to start with the
//! `function` and the name that the identifier gives, read from the source text.
//!
//! The tests print a summary (run with `--nocapture`).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use revm::primitives::U256;
use serde_json::Value;

use crate::ethdebug_output;

use ethdebug_output::{
    Exit, Output, Step, call_data, compile, execute_allowing_reverts, repo_root, source_number,
};

const STOP: u8 = 0x00;
const JUMP: u8 = 0x56;
const JUMPI: u8 = 0x57;
const JUMPDEST: u8 = 0x5b;
const RETURN: u8 = 0xf3;
const REVERT: u8 = 0xfd;
const INVALID: u8 = 0xfe;

const DISPATCHER: &str = "$solcore$dispatch$main";

/// The identifier that stands for a function with none: a lifted lambda.
const ANONYMOUS: &str = "(anonymous)";

/// Source path, offset and length of a declaration.
type Declaration = (String, u64, u64);

/// A source range: source id, offset and length.
type SourceRange = (u64, u64, u64);

/// A function as a context names it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Named {
    identifier: String,
    declaration: Option<Declaration>,
    activation: String,
}

/// A source range `{"source": {"id"}, "range": {"offset", "length"}}`.
fn range_of(value: &Value) -> Option<SourceRange> {
    Some((
        value["source"]["id"].as_str()?.parse().ok()?,
        value["range"]["offset"].as_u64()?,
        value["range"]["length"].as_u64()?,
    ))
}

/// What the context of an instruction of a program says about calls.
#[derive(Clone, Default)]
struct Facts {
    invoke: Option<Named>,
    ret: Option<Named>,
    revert: Option<Named>,
    /// The source range of the `code` context.
    code: Option<SourceRange>,
}

/// The facts of every instruction of a program, by offset, and the path and
/// text of each source id.
struct Document {
    instructions: BTreeMap<u32, Facts>,
    paths: HashMap<u64, String>,
    texts: HashMap<u64, String>,
}

impl Document {
    fn read(output: &Output, program: &Value) -> Self {
        let sources = output.compilation()["sources"].as_array().unwrap().clone();
        let field = |name: &str| -> HashMap<u64, String> {
            sources
                .iter()
                .map(|source| {
                    (
                        source_number(&source["id"]),
                        source[name].as_str().unwrap().to_owned(),
                    )
                })
                .collect()
        };
        let paths = field("path");
        let named = |function: &Value| Named {
            identifier: function["identifier"]
                .as_str()
                .unwrap_or(ANONYMOUS)
                .to_owned(),
            declaration: range_of(&function["declaration"])
                .map(|(source, offset, length)| (paths[&source].clone(), offset, length)),
            activation: function["activation"].as_str().unwrap().to_owned(),
        };
        let instructions = program["instructions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|instruction| {
                let context = &instruction["context"];
                let facts = Facts {
                    invoke: context.get("invoke").map(&named),
                    ret: context.get("return").map(&named),
                    revert: context.get("revert").map(&named),
                    code: range_of(&context["code"]),
                };
                (instruction["offset"].as_u64().unwrap() as u32, facts)
            })
            .collect();
        Self {
            instructions,
            texts: field("contents"),
            paths,
        }
    }

    fn path(&self, source: u64) -> &str {
        &self.paths[&source]
    }

    /// The text of a source range.
    fn slice(&self, (source, offset, length): SourceRange) -> String {
        let bytes = self.texts[&source].as_bytes();
        String::from_utf8_lossy(&bytes[offset as usize..(offset + length) as usize]).into_owned()
    }
}

/// An open call in the raw trace.
#[derive(Clone, Copy)]
struct Open {
    /// The offset of the callee's `JUMPDEST`.
    entry: u32,
    /// The return address; none for a function that never returns.
    resume: Option<u32>,
    /// The offset of the `JUMP` that made the call.
    jump: u32,
}

/// What the raw trace says happened at one step, and the real stack after it.
#[derive(Default)]
struct Real {
    /// The `JUMP` that made the call whose frame this step opens. The frame is
    /// open after the `JUMP`, which has left the program counter at the entry of
    /// the callee.
    lands: Option<u32>,
    /// The `JUMP` of the call whose callee this step enters: this step is at the
    /// `JUMPDEST` that the `JUMP` landed on.
    arrives: Option<u32>,
    returns: bool,
    /// The entry of each open frame, outermost first, after the step.
    frames: Vec<u32>,
}

/// The real call stack after each step, from the steps and the code alone.
fn real_stack(code: &[u8], steps: &[Step]) -> Vec<Real> {
    let mut open: Vec<Open> = Vec::new();
    let mut pending: Option<Open> = None;
    let mut real = Vec::with_capacity(steps.len());
    for step in steps {
        let pc = step.pc as u32;
        let mut now = Real::default();
        if let Some(call) = pending.take() {
            assert_eq!(
                (pc, code[step.pc]),
                (call.entry, JUMPDEST),
                "a call that jumped at {} did not land on a JUMPDEST",
                call.jump
            );
            now.arrives = Some(call.jump);
        }
        if code[step.pc] == JUMP {
            let target = step.stack.last().map(|word| word.saturating_to::<u32>());
            if let Some(target) = target {
                if open.last().is_some_and(|call| call.resume == Some(target)) {
                    open.pop();
                    now.returns = true;
                } else if code.get(step.pc + 1) == Some(&JUMPDEST)
                    && step.stack[..step.stack.len() - 1].contains(&U256::from(pc + 1))
                {
                    let call = Open {
                        entry: target,
                        resume: Some(pc + 1),
                        jump: pc,
                    };
                    pending = Some(call);
                    open.push(call);
                    now.lands = Some(pc);
                } else if code.get(step.pc + 1) == Some(&INVALID) {
                    let call = Open {
                        entry: target,
                        resume: None,
                        jump: pc,
                    };
                    pending = Some(call);
                    open.push(call);
                    now.lands = Some(pc);
                }
            }
        }
        now.frames = open.iter().map(|call| call.entry).collect();
        real.push(now);
    }
    real
}

/// One open call, as the contexts say.
struct Frame {
    function: Named,
    /// The offset of the callee's `JUMPDEST`, which the `invoke` of the `JUMP`
    /// that made the call does not tell: known once the `invoke` of the
    /// `JUMPDEST` has run.
    entry: Option<u32>,
    /// The step whose `invoke` opened the frame.
    opened: usize,
    /// The source range of the instruction that made the call.
    call_site: Option<SourceRange>,
}

/// What a debugger that applied the contexts sees after a step.
struct View {
    /// The identifiers on the stack, outermost first.
    names: Vec<String>,
    /// Whether the step opened a frame.
    landed: bool,
    /// The source text of the call that opened it.
    call_site: Option<String>,
}

/// What the check of one run found.
#[derive(Default)]
struct Report {
    steps: usize,
    invokes: usize,
    returns: usize,
    reverts: usize,
    max_depth: usize,
    /// The most frames of one function that were open at once, by identifier.
    max_open: BTreeMap<String, usize>,
    functions: BTreeSet<(String, Option<Declaration>)>,
    /// The offsets of the `JUMPDEST`s that the run entered.
    entered: BTreeSet<u32>,
    mismatches: Vec<String>,
    views: Vec<View>,
    /// The functions on the stack after the last step.
    halt: Vec<String>,
    /// Steps before which the stack names a function, and those of them in a
    /// function of the library (a source under `std/`).
    named: usize,
    library: usize,
    /// The library steps by who called into the library, see [`caller_of`].
    callers: BTreeMap<String, usize>,
}

impl Report {
    fn add(&mut self, other: Report) {
        self.steps += other.steps;
        self.invokes += other.invokes;
        self.returns += other.returns;
        self.reverts += other.reverts;
        self.max_depth = self.max_depth.max(other.max_depth);
        for (name, open) in other.max_open {
            let most = self.max_open.entry(name).or_default();
            *most = (*most).max(open);
        }
        self.functions.extend(other.functions);
        self.entered.extend(other.entered);
        self.mismatches.extend(other.mismatches);
        self.named += other.named;
        self.library += other.library;
        for (who, steps) in other.callers {
            *self.callers.entry(who).or_default() += steps;
        }
    }
}

fn is_library(function: &Named) -> bool {
    function
        .declaration
        .as_ref()
        .is_some_and(|(path, _, _)| path.starts_with("std/"))
}

/// Who called into the library, for a step whose function is in the library: the
/// lowest function of the run of library functions on top of the stack was
/// called by the function below it.
fn caller_of(stack: &[Frame], document: &Document) -> String {
    let run = stack
        .iter()
        .rev()
        .take_while(|frame| is_library(&frame.function))
        .count();
    if run == stack.len() {
        return "entry code".to_owned();
    }
    let below = &stack[stack.len() - run - 1];
    let site = stack[stack.len() - run].call_site;
    if below.function.declaration.is_none() {
        // A function that the compiler made, which has no line to name.
        return below.function.identifier.clone();
    }
    match site {
        Some(range) if !document.path(range.0).starts_with("std/") => {
            if document.slice(range).trim().is_empty() {
                "user code, empty call site"
            } else {
                "user line"
            }
        }
        _ => "user code, no call site",
    }
    .to_owned()
}

/// Follows the contexts of the instructions that ran, and compares the stack
/// with the real one. `exit` is how the transaction ended, when known.
fn check(code: &[u8], document: &Document, steps: &[Step], exit: Option<Exit>) -> Report {
    let mut report = Report::default();
    let real = real_stack(code, steps);
    let mut stack: Vec<Frame> = Vec::new();
    let mut mismatches: Vec<String> = Vec::new();
    // The function that each activation names, and the entry of that function.
    let mut activations: HashMap<String, (String, Option<Declaration>, u32)> = HashMap::new();
    for (at, step) in steps.iter().enumerate() {
        let pc = step.pc as u32;
        let opcode = code[step.pc];
        let facts = document.instructions.get(&pc).cloned().unwrap_or_default();
        let now = &real[at];
        report.steps += 1;
        if let Some(top) = stack.last() {
            report.named += 1;
            if is_library(&top.function) {
                report.library += 1;
                *report
                    .callers
                    .entry(caller_of(&stack, document))
                    .or_default() += 1;
            }
        }
        let mut say = |message: String| {
            if mismatches.len() < 40 {
                mismatches.push(format!("step {at} (pc {pc}): {message}"));
            }
        };
        // Property 1: the contexts are at the steps that open and close a frame:
        // an `invoke` is at the `JUMP` that makes a call and at the `JUMPDEST` that
        // it lands on, and nowhere else.
        if (now.lands.is_some() || now.arrives.is_some()) != facts.invoke.is_some() {
            say(match (now.lands, now.arrives) {
                (Some(jump), _) => {
                    format!("the call at {jump} entered a function, but there is no invoke")
                }
                (_, Some(jump)) => {
                    format!("the call at {jump} landed on its function, but there is no invoke")
                }
                _ => "an invoke where no function was entered".to_owned(),
            });
        }
        if now.returns != facts.ret.is_some() {
            say(if now.returns {
                "a function returned, but there is no return".to_owned()
            } else {
                "a return where no function returned".to_owned()
            });
        }
        for (what, named) in [
            ("invoke", &facts.invoke),
            ("return", &facts.ret),
            ("revert", &facts.revert),
        ] {
            if let Some(named) = named {
                // An invoke is at the entry of its function; a return or a revert
                // is inside the function that is on top.
                let entry = if what == "invoke" {
                    (opcode == JUMPDEST).then_some(pc)
                } else {
                    stack.last().and_then(|frame| frame.entry)
                };
                if let Some(entry) = entry {
                    let known = activations
                        .entry(named.activation.clone())
                        .or_insert_with(|| {
                            (named.identifier.clone(), named.declaration.clone(), entry)
                        });
                    // Property 5.
                    if *known != (named.identifier.clone(), named.declaration.clone(), entry) {
                        say(format!(
                            "the activation `{}` of the {what} names `{}` entered at {entry}, and `{}` entered at {}",
                            named.activation, named.identifier, known.0, known.2
                        ));
                    }
                }
            }
        }

        let mut landed = false;
        if let Some(invoked) = &facts.invoke {
            report.invokes += 1;
            if opcode != JUMP && opcode != JUMPDEST {
                say(format!(
                    "an invoke on opcode {opcode:#x}, not a JUMP or a JUMPDEST"
                ));
            }
            // The rule of the format's reference viewer: an `invoke` of the
            // function on top of the stack, on the step after the one whose
            // `invoke` opened that frame, is the same call, and roots the frame at
            // this step. Any other `invoke` opens a frame.
            let same_call = stack.last_mut().filter(|top| {
                top.function == *invoked && top.entry.is_none() && top.opened + 1 == at
            });
            if let Some(top) = same_call {
                top.entry = (opcode == JUMPDEST).then_some(pc);
                report.entered.insert(pc);
            } else {
                landed = true;
                stack.push(Frame {
                    function: invoked.clone(),
                    entry: (opcode == JUMPDEST).then_some(pc),
                    opened: at,
                    // The range of the `JUMP` that made the call.
                    call_site: facts.code,
                });
                report
                    .functions
                    .insert((invoked.identifier.clone(), invoked.declaration.clone()));
                if opcode == JUMPDEST {
                    report.entered.insert(pc);
                }
            }
            report.max_depth = report.max_depth.max(stack.len());
            let open = stack
                .iter()
                .filter(|frame| frame.function == *invoked)
                .count();
            let most = report
                .max_open
                .entry(invoked.identifier.clone())
                .or_default();
            *most = (*most).max(open);
        }
        // Property 4: a revert names the function on top, before and after.
        let open_before = at > 0 && !real[at - 1].frames.is_empty();
        let reverts = opcode == REVERT && open_before;
        if reverts != facts.revert.is_some() {
            say(if reverts {
                "a REVERT inside a function has no revert".to_owned()
            } else if opcode == REVERT {
                "a revert on a REVERT with nothing open".to_owned()
            } else {
                format!("a revert on opcode {opcode:#x}, not a REVERT")
            });
        }
        if let Some(reverted) = &facts.revert {
            report.reverts += 1;
            if stack.last().map(|top| &top.function) != Some(reverted) {
                say(format!(
                    "the revert names `{}`, but `{}` is on top",
                    reverted.identifier,
                    stack
                        .last()
                        .map_or("nothing", |top| top.function.identifier.as_str())
                ));
            }
        }
        if let Some(returned) = &facts.ret {
            report.returns += 1;
            if opcode != JUMP {
                say(format!("a return on opcode {opcode:#x}, not a JUMP"));
            }
            // Property 3.
            match stack.pop() {
                Some(frame) if frame.function == *returned => {}
                Some(frame) => say(format!(
                    "the return names `{}`, but `{}` was open",
                    returned.identifier, frame.function.identifier
                )),
                None => say("the return finds an empty stack".to_owned()),
            }
        }

        // Property 2.
        // A frame that the `JUMP` opened has no entry until the `JUMPDEST`, which is
        // checked at the next step.
        let described: Vec<Option<u32>> = stack.iter().map(|frame| frame.entry).collect();
        let agrees = described.len() == now.frames.len()
            && described
                .iter()
                .zip(&now.frames)
                .all(|(described, real)| described.is_none_or(|entry| entry == *real));
        if !agrees {
            say(format!(
                "the contexts give the frames {described:?}, the trace {:?}",
                now.frames
            ));
        }
        report.views.push(View {
            names: stack
                .iter()
                .map(|frame| frame.function.identifier.clone())
                .collect(),
            landed,
            call_site: stack
                .last()
                .filter(|_| landed)
                .and_then(|frame| frame.call_site)
                .map(|range| document.slice(range)),
        });
    }

    report.mismatches = mismatches;
    // Property 6.
    if let Some(last) = steps.last() {
        let opcode = code[last.pc];
        let expected = match exit {
            Some(Exit::Stop) => STOP,
            Some(Exit::Return) => RETURN,
            Some(Exit::Revert) => REVERT,
            None => RETURN,
        };
        if opcode != expected {
            report.mismatches.push(format!(
                "the run ends with opcode {opcode:#x} at {}, not {expected:#x}",
                last.pc
            ));
        }
        report.halt = report
            .views
            .last()
            .map(|view| view.names.clone())
            .unwrap_or_default();
    }
    report
}

/// A word of a call.
#[derive(Clone, Copy)]
enum Word {
    N(u64),
    Max,
}

/// What a call does.
#[derive(Clone, Copy)]
enum Outcome {
    /// It returns or stops; the result is not looked at.
    Done,
    /// It returns, and the contract has this word in its first storage slot.
    Stores(u64),
    /// It reverts, with revert data of this many bytes.
    Reverts(usize),
}

/// A point of the stack: right after a function was entered, the functions on
/// the stack are exactly `stack` and the source text of the call that entered
/// the top one is `call_site`.
struct Point {
    stack: &'static [&'static str],
    call_site: Option<&'static str>,
}

/// A call of a contract, and what the described stack must say about it.
struct Plan {
    signature: &'static str,
    arguments: &'static [Word],
    outcome: Outcome,
    /// Points that the run reaches, in this order.
    points: &'static [Point],
    /// How many times the run enters each function, by identifier.
    entered: &'static [(&'static str, usize)],
    /// The functions on the stack when the transaction ends, when the plan says.
    halt: Option<&'static [&'static str]>,
}

impl Plan {
    /// A call that returns, and nothing else is asserted about but the stack at
    /// the end.
    const fn done(signature: &'static str, halt: &'static [&'static str]) -> Self {
        Self {
            signature,
            arguments: &[],
            outcome: Outcome::Done,
            points: &[],
            entered: &[],
            halt: Some(halt),
        }
    }
}

/// What the plan of a call finds wrong with its report.
fn unmet(plan: &Plan, report: &Report) -> Vec<String> {
    let mut found = Vec::new();
    let mut from = 0;
    for point in plan.points {
        let at = report.views[from..]
            .iter()
            .position(|view| view.landed && view.names == point.stack);
        let Some(at) = at else {
            found.push(format!(
                "{}: the stack {:?} is never reached after step {from}",
                plan.signature, point.stack
            ));
            continue;
        };
        let view = &report.views[from + at];
        if let Some(text) = point.call_site
            && view.call_site.as_deref() != Some(text)
        {
            found.push(format!(
                "{}: {:?} was entered by the call `{}`, not `{text}`",
                plan.signature,
                point.stack,
                view.call_site.as_deref().unwrap_or("(no range)")
            ));
        }
        from += at + 1;
    }
    for (name, times) in plan.entered {
        let entered = report
            .views
            .iter()
            .filter(|view| view.landed && view.names.last().is_some_and(|top| top == name))
            .count();
        if entered != *times {
            found.push(format!(
                "{}: `{name}` was entered {entered} times, not {times}",
                plan.signature
            ));
        }
    }
    if let Some(halt) = plan.halt
        && report.halt != halt
    {
        found.push(format!(
            "{}: the stack at the end is {:?}, not {halt:?}",
            plan.signature, report.halt
        ));
    }
    found
}

/// A contract of a fixture and the calls that run it.
struct Entry {
    fixture: &'static str,
    contract: &'static str,
    calls: &'static [Plan],
}

/// A contract whose `main` ends in the entry code of the section, with no
/// function open.
const MAIN: &[Plan] = &[Plan::done("main()", &[])];

const ENTRIES: &[Entry] = &[
    Entry {
        fixture: "storage-fields",
        contract: "StorageFields",
        calls: MAIN,
    },
    Entry {
        fixture: "stack-values",
        contract: "StackValues",
        calls: MAIN,
    },
    Entry {
        fixture: "scopes",
        contract: "Scopes",
        calls: &[
            Plan::done("loop_sum()", RETURNED),
            Plan {
                arguments: &[Word::N(1)],
                ..Plan::done("block_sum(uint256)", RETURNED)
            },
            Plan::done("captured()", RETURNED),
        ],
    },
    Entry {
        fixture: "scopes",
        contract: "Hiding",
        calls: MAIN,
    },
    Entry {
        fixture: "calls",
        contract: "Calls",
        calls: CALLS,
    },
];

/// The depth that `Calls.recurse` is asked for.
const RECURSION: u64 = 4;

/// A point: after the entry of the function that the last name of `stack` says,
/// by the call at `call_site`.
const fn at(stack: &'static [&'static str], call_site: &'static str) -> Point {
    Point {
        stack,
        call_site: Some(call_site),
    }
}

const D: &str = DISPATCHER;

/// The functions on the stack at the end of a call that returns: the dispatcher
/// and `return_`, which is the last function that runs.
const RETURNED: &[&str] = &[D, "return_"];

const CALLS: &[Plan] = &[
    // nested: dispatcher, chain, outer, middle, inner, and the library operators
    // that each of them uses. The text of the call that entered each is the
    // expression of the source.
    Plan {
        signature: "chain(uint256)",
        arguments: &[Word::N(3)],
        outcome: Outcome::Stores(17),
        points: &[
            at(&[D, "chain"], "fn(args)"),
            at(&[D, "chain", "outer"], "outer(n)"),
            at(&[D, "chain", "outer", "middle"], "middle(n)"),
            at(&[D, "chain", "outer", "middle", "inner"], "inner(n)"),
            at(
                &[D, "chain", "outer", "middle", "inner", "mul"],
                "n * uint256(2)",
            ),
            at(
                &[D, "chain", "outer", "middle", "add"],
                "inner(n) + uint256(10)",
            ),
            at(&[D, "chain", "outer", "add"], "middle(n) + uint256(1)"),
            at(&[D, "chain", "assign"], "seed = outer(n);"),
        ],
        entered: &[("outer", 1), ("middle", 1), ("inner", 1)],
        halt: Some(RETURNED),
    },
    // a loop that calls a function
    Plan {
        signature: "looped(uint256)",
        arguments: &[Word::N(5)],
        outcome: Outcome::Stores(15),
        points: &[
            at(&[D, "looped", "repeat"], "repeat(n)"),
            at(&[D, "looped", "repeat", "lt"], "i < n"),
            at(&[D, "looped", "repeat", "bump"], "bump(acc)"),
            at(&[D, "looped", "repeat", "bump", "add"], "x + uint256(3)"),
            at(&[D, "looped", "repeat", "add"], "i + uint256(1)"),
            at(&[D, "looped", "repeat", "bump"], "bump(acc)"),
            at(&[D, "looped", "repeat", "bump"], "bump(acc)"),
            at(&[D, "looped", "repeat", "bump"], "bump(acc)"),
            at(&[D, "looped", "repeat", "bump"], "bump(acc)"),
            at(&[D, "looped", "assign"], "seed = repeat(n);"),
        ],
        entered: &[("repeat", 1), ("bump", 5)],
        halt: Some(RETURNED),
    },
    // a library operator on runtime operands
    Plan {
        signature: "operator(uint256,uint256)",
        arguments: &[Word::N(7), Word::N(8)],
        outcome: Outcome::Stores(15),
        points: &[
            at(&[D, "operator"], "fn(args)"),
            at(&[D, "operator", "add"], "a + b"),
            at(
                &[D, "operator", "add", "uAddChecked"],
                "uAddChecked(Typedef.rep(x), Typedef.rep(y), not_(0))",
            ),
            at(&[D, "operator", "assign"], "seed = a + b;"),
        ],
        entered: &[("operator", 1), ("uAddChecked", 1)],
        halt: Some(RETURNED),
    },
    // recursion: n + 1 activations of `down` at once, and the operator of each
    // after the call that returned
    Plan {
        signature: "recurse(uint256)",
        arguments: &[Word::N(RECURSION)],
        outcome: Outcome::Stores(RECURSION),
        points: &[
            at(&[D, "recurse", "down"], "down(n)"),
            at(&[D, "recurse", "down", "down"], "down(n - uint256(1))"),
            at(
                &[D, "recurse", "down", "down", "down"],
                "down(n - uint256(1))",
            ),
            at(
                &[D, "recurse", "down", "down", "down", "down"],
                "down(n - uint256(1))",
            ),
            at(
                &[D, "recurse", "down", "down", "down", "down", "down"],
                "down(n - uint256(1))",
            ),
            at(
                &[D, "recurse", "down", "down", "down", "down", "add"],
                "down(n - uint256(1)) + uint256(1)",
            ),
            at(
                &[D, "recurse", "down", "down", "down", "add"],
                "down(n - uint256(1)) + uint256(1)",
            ),
            at(
                &[D, "recurse", "down", "down", "add"],
                "down(n - uint256(1)) + uint256(1)",
            ),
            at(
                &[D, "recurse", "down", "add"],
                "down(n - uint256(1)) + uint256(1)",
            ),
        ],
        entered: &[("down", RECURSION as usize + 1)],
        halt: Some(RETURNED),
    },
    // a function that starts with a loop: three rounds, each entering `bump`
    Plan {
        signature: "spin(uint256)",
        arguments: &[Word::N(3)],
        outcome: Outcome::Stores(3),
        points: &[
            at(&[D, "spin", "spinning"], "spinning(n)"),
            at(&[D, "spin", "spinning", "bump"], "bump(i)"),
            at(&[D, "spin", "spinning", "bump"], "bump(i)"),
            at(&[D, "spin", "spinning", "bump"], "bump(i)"),
            at(&[D, "spin", "assign"], "seed = spinning(n);"),
        ],
        entered: &[("spinning", 1), ("bump", 3)],
        halt: Some(RETURNED),
    },
    // a recursive function that starts with a loop: the loop of an activation
    // runs before the call of the next one, and each of the three activations
    // enters `bump` twice
    Plan {
        signature: "nested(uint256)",
        arguments: &[Word::N(2)],
        outcome: Outcome::Stores(2),
        points: &[
            at(&[D, "nested", "nest"], "nest(n)"),
            at(&[D, "nested", "nest", "bump"], "bump(i)"),
            at(&[D, "nested", "nest", "bump"], "bump(i)"),
            at(&[D, "nested", "nest", "nest"], "nest(n - uint256(1))"),
            at(&[D, "nested", "nest", "nest", "bump"], "bump(i)"),
            at(&[D, "nested", "nest", "nest", "bump"], "bump(i)"),
            at(
                &[D, "nested", "nest", "nest", "nest"],
                "nest(n - uint256(1))",
            ),
            at(&[D, "nested", "nest", "nest", "nest", "bump"], "bump(i)"),
        ],
        entered: &[("nest", 3), ("bump", 6)],
        halt: Some(RETURNED),
    },
    // a revert in the library, four functions below the user's operator
    Plan {
        signature: "operator(uint256,uint256)",
        arguments: &[Word::Max, Word::N(1)],
        outcome: Outcome::Reverts(0x24),
        points: &[
            at(
                &[D, "operator", "add", "uAddChecked", "panic"],
                "panic(0x11)",
            ),
            at(
                &[D, "operator", "add", "uAddChecked", "panic", "revert_"],
                "revert_(0, 0x24)",
            ),
        ],
        entered: &[("revert_", 1)],
        halt: Some(&[D, "operator", "add", "uAddChecked", "panic", "revert_"]),
    },
    // a revert that a user function asks for
    Plan {
        signature: "refuse(uint256)",
        arguments: &[Word::N(0)],
        outcome: Outcome::Reverts(0),
        points: &[
            at(&[D, "refuse", "guarded"], "guarded(n)"),
            at(&[D, "refuse", "guarded", "revertEmpty"], "revertEmpty()"),
            at(
                &[D, "refuse", "guarded", "revertEmpty", "revert_"],
                "revert_(0, 0)",
            ),
        ],
        entered: &[("revert_", 1)],
        halt: Some(&[D, "refuse", "guarded", "revertEmpty", "revert_"]),
    },
    // the same function without the revert
    Plan {
        signature: "refuse(uint256)",
        arguments: &[Word::N(5)],
        outcome: Outcome::Stores(5),
        points: &[at(&[D, "refuse", "guarded"], "guarded(n)")],
        entered: &[("revert_", 0), ("revertEmpty", 0)],
        halt: Some(RETURNED),
    },
];

/// A compiled contract and what its runs did.
struct Run {
    creation_code: Vec<u8>,
    runtime_code: Vec<u8>,
    creation: Document,
    runtime: Document,
    creation_steps: Vec<Step>,
    call_steps: Vec<Vec<Step>>,
    exits: Vec<Exit>,
    stored: Vec<U256>,
    /// The revert data of each call that reverted.
    revert_data: Vec<usize>,
}

fn run(entry: &Entry) -> Run {
    let dir = repo_root().join("tests/ethdebug").join(entry.fixture);
    let output = compile(&dir, &["--ethdebug"]);
    let [(creation_json, creation_code), (runtime_json, runtime_code)] =
        output.programs(entry.contract);
    let creation = Document::read(&output, &creation_json);
    let runtime = Document::read(&output, &runtime_json);

    let init = output.bytes(&format!("{}.bin", entry.contract));
    let deployed = output.bytes(&format!("{}.bin-runtime", entry.contract));
    let data: Vec<Vec<u8>> = entry
        .calls
        .iter()
        .map(|plan| {
            let words: Vec<U256> = plan
                .arguments
                .iter()
                .map(|word| match word {
                    Word::N(n) => U256::from(*n),
                    Word::Max => U256::MAX,
                })
                .collect();
            call_data(plan.signature, &words)
        })
        .collect();
    let execution = execute_allowing_reverts(&init, &deployed, &data);
    Run {
        creation_code,
        runtime_code,
        creation,
        runtime,
        creation_steps: execution.creation,
        call_steps: execution.calls,
        exits: execution.exits,
        stored: execution
            .storage_after
            .iter()
            .map(|storage| storage.get(&U256::ZERO).copied().unwrap_or_default())
            .collect(),
        revert_data: execution.revert_data,
    }
}

/// What a call must have done, as the transaction says it.
fn outcome_errors(plan: &Plan, at: usize, run: &Run) -> Vec<String> {
    let mut found = Vec::new();
    match plan.outcome {
        Outcome::Done => {
            if run.exits[at] == Exit::Revert {
                found.push(format!("{}: reverted", plan.signature));
            }
        }
        Outcome::Stores(word) => {
            if run.exits[at] == Exit::Revert {
                found.push(format!("{}: reverted", plan.signature));
            }
            if run.stored[at] != U256::from(word) {
                found.push(format!(
                    "{}: stored {}, not {word}",
                    plan.signature, run.stored[at]
                ));
            }
        }
        Outcome::Reverts(length) => {
            if run.exits[at] != Exit::Revert {
                found.push(format!("{}: did not revert", plan.signature));
            } else if run.revert_data[at] != length {
                found.push(format!(
                    "{}: revert data of {} bytes, not {length}",
                    plan.signature, run.revert_data[at]
                ));
            }
        }
    }
    found
}

/// Everything that is wrong with a call of a contract: what the contexts say
/// against the real stack, and what the plan says.
fn problems(plan: &Plan, at: usize, run: &Run, document: &Document) -> (Report, Vec<String>) {
    let report = check(
        &run.runtime_code,
        document,
        &run.call_steps[at],
        Some(run.exits[at]),
    );
    let mut found: Vec<String> = report
        .mismatches
        .iter()
        .map(|m| format!("{}: {m}", plan.signature))
        .collect();
    found.extend(unmet(plan, &report));
    found.extend(declarations_read_as_their_names(document, &report));
    found.extend(outcome_errors(plan, at, run));
    (report, found)
}

fn percent(part: usize, whole: usize) -> String {
    if whole == 0 {
        "n/a".to_owned()
    } else {
        format!("{:.1}%", 100.0 * part as f64 / whole as f64)
    }
}

/// Properties 1 to 6 at every executed step of every contract, so that the
/// contexts of the program describe the stack of the running code.
#[test]
fn the_call_stack_that_the_contexts_describe_is_the_stack_of_the_running_code() {
    // The programs are compiled side by side; the runs that follow need none of
    // them again.
    ethdebug_output::for_each_in_parallel(
        ENTRIES
            .iter()
            .map(|entry| entry.fixture)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        |fixture| {
            compile(
                &repo_root().join("tests/ethdebug").join(fixture),
                &["--ethdebug"],
            );
        },
    );
    for entry in ENTRIES {
        let label = format!("{} {}", entry.fixture, entry.contract);
        let run = run(entry);
        let mut errors = Vec::new();
        let creation = check(&run.creation_code, &run.creation, &run.creation_steps, None);
        errors.extend(creation.mismatches.iter().map(|m| format!("creation: {m}")));
        let mut runtime = Report::default();
        for (at, plan) in entry.calls.iter().enumerate() {
            let (report, found) = problems(plan, at, &run, &run.runtime);
            errors.extend(found);
            println!(
                "{label}: {}{:?}: {} steps, {} invokes, {} returns, {} reverts, deepest stack {}, {} frames open at the end",
                plan.signature,
                plan.arguments
                    .iter()
                    .map(|word| match word {
                        Word::N(n) => n.to_string(),
                        Word::Max => "max".to_owned(),
                    })
                    .collect::<Vec<_>>(),
                report.steps,
                report.invokes,
                report.returns,
                report.reverts,
                report.max_depth,
                report.halt.len()
            );
            runtime.add(report);
        }
        let described = run
            .runtime
            .instructions
            .values()
            .filter(|facts| facts.invoke.is_some())
            .count();
        println!(
            "{label}: creation {} steps, {} invokes, {} returns; runtime {} steps, {} invokes, {} returns, {} reverts, deepest stack {}, {} distinct functions entered of {described} that have an invoke, {} mismatches",
            creation.steps,
            creation.invokes,
            creation.returns,
            runtime.steps,
            runtime.invokes,
            runtime.returns,
            runtime.reverts,
            runtime.max_depth,
            runtime.entered.len(),
            errors.len()
        );
        println!(
            "{label}: runtime: {} of {} steps are inside a function; {} of those are inside the library, called from: {:?}; the line of user code that called into the library is named at {} of the library steps",
            percent(runtime.named, runtime.steps),
            runtime.steps,
            runtime.library,
            runtime.callers,
            percent(
                runtime.callers.get("user line").copied().unwrap_or(0),
                runtime.library
            )
        );
        assert!(
            errors.is_empty(),
            "{label}: {} problems, the first ones:\n{}",
            errors.len(),
            errors[..errors.len().min(10)].join("\n")
        );
        // A check that passes because nothing was said would be worthless.
        assert!(runtime.invokes > 0, "{label}: no function was invoked");
        assert!(runtime.returns > 0, "{label}: no function returned");
        assert!(
            runtime
                .functions
                .iter()
                .any(|(name, _)| !name.starts_with('$')),
            "{label}: only generated functions were seen"
        );
        // Every library step that user code made is under a line of the source
        // that made the call. The other callers are the entry code and the
        // functions that the compiler made, which have no line.
        for failure in ["user code, no call site", "user code, empty call site"] {
            assert_eq!(
                runtime.callers.get(failure).copied().unwrap_or(0),
                0,
                "{label}: library steps called from user code that names no line: {:?}",
                runtime.callers
            );
        }
        if entry.fixture == "calls" {
            calls_fixture(&label, &runtime);
        }
    }
}

/// What is wrong with the declarations of the functions that a run entered: a
/// declaration is the text of a function that has the identifier's name, so it
/// starts with `function` and the name, in the source text.
fn declarations_read_as_their_names(document: &Document, report: &Report) -> Vec<String> {
    let mut found = Vec::new();
    for (identifier, declaration) in &report.functions {
        let Some((path, offset, length)) = declaration else {
            continue;
        };
        let (id, _) = document
            .paths
            .iter()
            .find(|(_, candidate)| *candidate == path)
            .expect("the path of a declaration");
        let text = document.slice((*id, *offset, *length));
        let words: Vec<&str> = text
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
            .filter(|word| !word.is_empty())
            .take(2)
            .collect();
        let expected: &[&str] = if identifier == ANONYMOUS {
            // The source text of a lambda: `lam (x: t) -> u { ... }`.
            &["lam"]
        } else {
            &["function", identifier.as_str()]
        };
        if words.get(..expected.len()) != Some(expected) {
            found.push(format!(
                "the declaration of `{identifier}` in {path} reads `{}`",
                text.lines().next().unwrap_or("")
            ));
        }
    }
    found
}

/// What the fixture `calls` makes certain: its functions are on the stack, a
/// library operator is one call deeper than its user, a loop calls a function
/// each time round, and the recursion is as deep as the call asked.
fn calls_fixture(label: &str, report: &Report) {
    for name in [
        "chain", "outer", "middle", "inner", "repeat", "bump", "down", "spinning", "nest",
        "guarded", "add",
    ] {
        assert!(
            report
                .functions
                .iter()
                .any(|(identifier, _)| identifier == name),
            "{label}: `{name}` was never invoked"
        );
    }
    // down(n) calls down(n - 1) until down(0): n + 1 activations at once.
    assert_eq!(
        report.max_open.get("down").copied(),
        Some(RECURSION as usize + 1),
        "{label}: the deepest recursion"
    );
    assert!(
        report.max_depth >= 6,
        "{label}: deepest stack {}",
        report.max_depth
    );
}

/// A checker that cannot fail proves nothing. Each of these faults of the
/// program is found: a `return` and an `invoke` that are left out, an `invoke`
/// at a branch inside a function, a `return` at a `JUMP` that returns nowhere,
/// a `revert` that is left out and a function that is named wrongly.
#[test]
fn the_check_reports_a_program_with_a_fault() {
    let entry = ENTRIES
        .iter()
        .find(|entry| entry.fixture == "calls")
        .unwrap();
    let run = run(entry);
    // The call of `operator` that reverts, and `chain`.
    let reverting = entry
        .calls
        .iter()
        .position(|plan| matches!(plan.outcome, Outcome::Reverts(0x24)))
        .unwrap();
    let chain = 0;
    let doc = &run.runtime;
    for at in [chain, reverting] {
        let (_, found) = problems(&entry.calls[at], at, &run, doc);
        assert!(found.is_empty(), "the program as it is: {found:?}");
    }

    let executed = |at: usize| -> Vec<u32> {
        let mut pcs: Vec<u32> = Vec::new();
        for step in &run.call_steps[at] {
            if !pcs.contains(&(step.pc as u32)) {
                pcs.push(step.pc as u32);
            }
        }
        pcs
    };
    let copy = |document: &Document| Document {
        instructions: document.instructions.clone(),
        paths: document.paths.clone(),
        texts: document.texts.clone(),
    };
    let first_with = |at: usize, wanted: &dyn Fn(&Facts) -> bool| -> u32 {
        executed(at)
            .into_iter()
            .find(|pc| wanted(&doc.instructions[pc]))
            .expect("an executed instruction with the context")
    };
    let a_name = doc
        .instructions
        .values()
        .find_map(|facts| facts.invoke.clone())
        .unwrap();

    type Fault<'a> = (&'a str, usize, Box<dyn Fn(&mut Document) + 'a>);
    let faults: Vec<Fault> = vec![
        (
            "without a return",
            chain,
            Box::new(|d| {
                let pc = first_with(chain, &|f| f.ret.is_some());
                d.instructions.get_mut(&pc).unwrap().ret = None;
            }),
        ),
        (
            "without an invoke at the jump of a call",
            chain,
            Box::new(|d| {
                let pc = first_with(chain, &|f| f.invoke.is_some());
                assert_eq!(run.runtime_code[pc as usize], JUMP);
                d.instructions.get_mut(&pc).unwrap().invoke = None;
            }),
        ),
        (
            "without an invoke at the entry of a function",
            chain,
            Box::new(|d| {
                let code = &run.runtime_code;
                let pc = first_with(chain, &|f| f.invoke.is_some());
                let entry = executed(chain)
                    .into_iter()
                    .find(|at| {
                        *at > pc
                            && code[*at as usize] == JUMPDEST
                            && doc.instructions[at].invoke.is_some()
                    })
                    .expect("the entry that the call lands on");
                d.instructions.get_mut(&entry).unwrap().invoke = None;
            }),
        ),
        (
            "with an invoke at a branch inside a function",
            chain,
            Box::new(|d| {
                // A JUMPDEST that no call entered: a block of a function.
                let code = &run.runtime_code;
                let landed: BTreeSet<u32> = check(code, doc, &run.call_steps[chain], None).entered;
                let pc = executed(chain)
                    .into_iter()
                    .find(|pc| code[*pc as usize] == JUMPDEST && !landed.contains(pc))
                    .expect("a block start that is no entry");
                d.instructions.get_mut(&pc).unwrap().invoke = Some(a_name.clone());
            }),
        ),
        (
            "with a return at a jump that returns nowhere",
            chain,
            Box::new(|d| {
                // A JUMP or JUMPI inside a function that neither calls nor returns.
                let code = &run.runtime_code;
                let steps = &run.call_steps[chain];
                let real = real_stack(code, steps);
                let pc = (0..steps.len() - 1)
                    .find(|&at| {
                        (code[steps[at].pc] == JUMP || code[steps[at].pc] == JUMPI)
                            && !real[at].returns
                            && real[at].lands.is_none()
                            && !real[at].frames.is_empty()
                    })
                    .map(|at| steps[at].pc as u32)
                    .expect("a branch inside a function");
                d.instructions.get_mut(&pc).unwrap().ret = Some(a_name.clone());
            }),
        ),
        (
            "without a revert",
            reverting,
            Box::new(|d| {
                let pc = first_with(reverting, &|f| f.revert.is_some());
                d.instructions.get_mut(&pc).unwrap().revert = None;
            }),
        ),
        (
            "with a function named wrongly",
            chain,
            Box::new(|d| {
                for facts in d.instructions.values_mut() {
                    for named in [&mut facts.invoke, &mut facts.ret, &mut facts.revert]
                        .into_iter()
                        .flatten()
                    {
                        if named.identifier == "inner" {
                            named.identifier = "middle".to_owned();
                        }
                    }
                }
            }),
        ),
    ];
    for (what, at, mutate) in faults {
        let mut document = copy(doc);
        mutate(&mut document);
        let (_, found) = problems(&entry.calls[at], at, &run, &document);
        println!(
            "{what}: {} problems, the first: {}",
            found.len(),
            found.first().map_or("none", String::as_str)
        );
        assert!(!found.is_empty(), "a fault went unnoticed: {what}");
    }

    // Two functions that have the identifier, the declaration and the activation
    // of one another are told apart by the entry of each: `middle` is given the
    // names of `inner`.
    let named_like_inner = doc
        .instructions
        .values()
        .find_map(|facts| {
            facts
                .invoke
                .clone()
                .filter(|named| named.identifier == "inner")
        })
        .expect("an invoke of inner");
    let mut document = copy(doc);
    for facts in document.instructions.values_mut() {
        for named in [&mut facts.invoke, &mut facts.ret, &mut facts.revert]
            .into_iter()
            .flatten()
        {
            if named.identifier == "middle" {
                *named = named_like_inner.clone();
            }
        }
    }
    let (_, found) = problems(&entry.calls[chain], chain, &run, &document);
    assert!(
        found
            .iter()
            .any(|problem| problem.contains("the activation")),
        "two entries of one activation went unnoticed: {found:?}"
    );
}

/// A contract whose function joins two lambdas at an `if`: the call of the join
/// goes through a function that the compiler makes and the source does not
/// write.
const JOINED: &str = r#"
pragma solcore;
import * from std;
import * from std.dispatch;

contract Joined {
    function pick(n: uint256) public returns (uint256) {
        let x: word = Typedef.rep(n);
        let f: function (word) returns (word) = lam (a: word) -> word { return a + 1; };
        if (x < 100) {
            f = lam (a: word) -> word { return a + 2; };
        }
        return uint256(f(x));
    }
}
"#;

/// A function that the compiler made for no source text has its compiled name
/// and no declaration, and cannot be taken for a lambda, which has a declaration
/// that reads `lam` and no identifier. No function has neither.
#[test]
fn a_helper_that_the_compiler_made_is_not_taken_for_a_lambda() {
    let dir = ethdebug_output::write_program("joined", &[("main.sol", JOINED)]);
    let output = compile(&dir, &["--ethdebug"]);
    let _ = std::fs::remove_dir_all(&dir);
    let [_, (runtime_json, _)] = output.programs("Joined");
    let document = Document::read(&output, &runtime_json);
    let mut seen: BTreeSet<(String, bool)> = BTreeSet::new();
    for facts in document.instructions.values() {
        for named in [&facts.invoke, &facts.ret, &facts.revert]
            .into_iter()
            .flatten()
        {
            let anonymous = named.identifier == ANONYMOUS;
            assert!(
                !anonymous || named.declaration.is_some(),
                "a function with neither identifier nor declaration: {named:?}"
            );
            if named.identifier.starts_with("__dispatch") {
                assert_eq!(named.declaration, None, "the dispatcher has no text");
            }
            seen.insert((named.identifier.clone(), named.declaration.is_some()));
        }
    }
    assert!(
        seen.iter()
            .any(|(name, declared)| name.starts_with("__dispatch") && !declared),
        "no dispatcher among the described functions: {seen:?}"
    );
    assert!(
        seen.contains(&(ANONYMOUS.to_owned(), true)),
        "no lambda among the described functions: {seen:?}"
    );
    // The declaration of the lambda reads as a lambda.
    let report = Report {
        functions: document
            .instructions
            .values()
            .filter_map(|facts| facts.invoke.clone())
            .map(|named| (named.identifier, named.declaration))
            .collect(),
        ..Report::default()
    };
    assert_eq!(
        declarations_read_as_their_names(&document, &report),
        Vec::<String>::new()
    );
}
