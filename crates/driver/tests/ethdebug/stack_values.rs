//! The stack locations that `--ethdebug` advertises for parameters and locals,
//! checked against the stack of the running code.
//!
//! The fixtures are compiled with the driver at optimization level 0 with debug
//! information, deployed in revm, and called. An inspector records the program
//! counter and the whole stack before every executed opcode. The format says
//! that a debugger paused before step `k` applies the context of the opcode that
//! ran at step `k - 1`, so at every step the stack pointers of that opcode's
//! context are read from the real stack and judged:
//!
//! 1. the slot exists (slot 0 is the top of the stack);
//! 2. a variable's word changes between two observations only if an opcode that
//!    belongs to an assignment to it ran in between (checked for the variables
//!    of functions that run once, so that one activation is meant);
//! 3. where the test knows the value the source requires, the word is that
//!    value. This covers the pointers of the locals that two fixtures declare,
//!    not the pointers of the locals of the standard library, which only have
//!    to exist (1).
//!
//! Properties 1 and 2 are checked on every fixture with a runnable entry point
//! (`every_fixture_...`); property 3 only on the two with named values. A test
//! that passes because no location is advertised anywhere would be worthless,
//! so the named values are asserted to occur. Each test prints a summary (run
//! with `--nocapture`): the executed steps, the pointers evaluated, how many of
//! them were compared with a required value, the problems found, and for each
//! named local how many steps inside its function have a location.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    rc::Rc,
    sync::Arc,
};

use crate::ethdebug_output;
use revm::primitives::U256;

use ethdebug_output::{
    CALLER, Output, Step, call_data, compile_with_env, execute, repo_root, source_number,
};

/// Where a variable's pointer locates its bytes.
#[derive(Clone, Debug)]
enum PointerLocation {
    /// Stack slot counted from the top, with optional byte `offset` and `length`.
    Stack {
        slot: u64,
        offset: Option<u64>,
        length: Option<u64>,
    },
    /// A `virtual` region holding a constant expression, with optional `offset` and `length`.
    Virtual {
        expression: String,
        offset: Option<u64>,
        length: Option<u64>,
    },
}

/// The elementary type facts read from a variable's type description.
#[derive(Clone, Debug, Default)]
struct TypeInfo {
    kind: Option<String>,
    label: Option<String>,
    signed: bool,
}

/// One variable that an opcode's context lists.
#[derive(Clone)]
struct Listed {
    name: String,
    /// Offset of the declaring identifier, when it is in the fixture's own file:
    /// `None` for a field and for a variable that std declares.
    declaration: Option<u64>,
    /// Whether the variable is a parameter or local of some function.
    local: bool,
    ty: TypeInfo,
    /// The variable's pointer location, when it has one.
    location: Option<PointerLocation>,
}

/// The context of one opcode of the runtime program.
struct Instruction {
    /// Whether the opcode is `JUMPDEST`.
    is_jumpdest: bool,
    /// Offset and length of the source range the opcode was made from, when it
    /// lies in the fixture's own file.
    code: Option<(u64, u64)>,
    /// The source id of the range of any file, and whether the context is a
    /// remark of generated code.
    source: Option<u64>,
    generated: bool,
    variables: Vec<Listed>,
}

/// A parameter or local that the compiler says has no stack pointer, as a
/// declaration of the fixture's file or of another.
#[derive(Clone, Debug, PartialEq, Eq)]
struct MissingBinding {
    name: String,
    /// The offset of the declaring identifier, when the fixture's file declares it.
    declaration: Option<u64>,
}

/// What the compiler reported about the pointers it did not write, by the
/// offset of the opcode: the binding (none when the opcode lists none) and why.
type Missing = HashMap<usize, Vec<(Option<MissingBinding>, String)>>;

/// What one call of a contract saw.
struct Run {
    text: String,
    instructions: Rc<HashMap<usize, Instruction>>,
    missing: Rc<Missing>,
    /// The source id of the fixture's own file.
    main: u64,
    steps: Vec<Step>,
    /// The word in storage slot 0 after the call.
    stored: U256,
}

/// Compiles `tests/ethdebug/<fixture>/main.sol` with debug information, deploys
/// `contract` and makes each of `calls` (a signature and its arguments; none
/// for a contract without dispatch), one transaction each.
fn run_calls(fixture: &str, contract: &str, calls: &[(&str, &[u64])]) -> Vec<Run> {
    let (text, output) = compile_fixture(fixture, false);
    run_calls_from(&text, &output, contract, calls, false)
}

fn compile_fixture(fixture: &str, explain: bool) -> (String, Arc<Output>) {
    let dir = repo_root().join("tests/ethdebug").join(fixture);
    let text = std::fs::read_to_string(dir.join("main.sol")).unwrap();
    // The tests look up multi-line passages of the text, which have `\n` line
    // ends. `tests/ethdebug/.gitattributes` keeps a checkout from adding `\r`.
    assert!(
        !text.contains('\r'),
        "{fixture}: the fixture has CRLF line ends; see tests/ethdebug/.gitattributes"
    );
    let env: &[(&str, &str)] = if explain { &[EXPLAIN_MISSING] } else { &[] };
    let output = compile_with_env(&dir, &["--ethdebug"], env);
    (text, output)
}

fn run_calls_from(
    text: &str,
    output: &Output,
    contract: &str,
    calls: &[(&str, &[u64])],
    explain: bool,
) -> Vec<Run> {
    let init = output.bytes(&format!("{contract}.bin"));
    let runtime = output.bytes(&format!("{contract}.bin-runtime"));
    let program = output.json(&format!("{contract}_ethdebug-runtime.json"));
    let resources = output.resources();
    let types = &resources["types"];
    let compilation = output.compilation();
    let generated_sources: BTreeSet<u64> = compilation["sources"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|source| {
            source["path"]
                .as_str()
                .is_some_and(|path| path.starts_with("solcore:generated/"))
        })
        .map(|source| source_number(&source["id"]))
        .collect();
    let main_id = output.source_id("main.sol");

    let mut instructions = HashMap::new();
    for instruction in program["instructions"].as_array().unwrap() {
        let is_jumpdest = instruction["operation"]["mnemonic"] == "JUMPDEST";
        let context = &instruction["context"];
        let code = &context["code"];
        let source = code["source"]["id"]
            .as_str()
            .map(|_| source_number(&code["source"]["id"]));
        let generated = source.is_some_and(|id| generated_sources.contains(&id));
        let code = (code["source"]["id"] == main_id).then(|| {
            (
                code["range"]["offset"].as_u64().unwrap(),
                code["range"]["length"].as_u64().unwrap(),
            )
        });
        let variables = context["variables"]
            .as_array()
            .map(|variables| {
                variables
                    .iter()
                    .map(|variable| {
                        let raw_ty = &variable["type"];
                        let resolved_ty = raw_ty
                            .get("id")
                            .and_then(|id| id.as_str())
                            .map(|id| &types[id])
                            .unwrap_or(raw_ty);
                        let ty = TypeInfo {
                            kind: resolved_ty["kind"].as_str().map(str::to_owned),
                            label: resolved_ty["label"].as_str().map(str::to_owned),
                            signed: resolved_ty["signed"] == true,
                        };
                        let pointer = &variable["pointer"];
                        let location = match pointer["location"].as_str() {
                            Some("stack") => Some(PointerLocation::Stack {
                                slot: pointer["slot"].as_u64().unwrap(),
                                offset: pointer["offset"].as_u64(),
                                length: pointer["length"].as_u64(),
                            }),
                            Some("virtual") => Some(PointerLocation::Virtual {
                                expression: pointer["expression"].as_str().unwrap().to_owned(),
                                offset: pointer["offset"].as_u64(),
                                length: pointer["length"].as_u64(),
                            }),
                            _ => None,
                        };
                        Listed {
                            name: variable["identifier"].as_str().unwrap().to_owned(),
                            declaration: (variable["declaration"]["source"]["id"] == main_id)
                                .then(|| variable["declaration"]["range"]["offset"].as_u64())
                                .flatten(),
                            local: variable.get("declaration").is_some(),
                            ty,
                            location,
                        }
                    })
                    .collect()
            })
            .unwrap_or_default();
        instructions.insert(
            instruction["offset"].as_u64().unwrap() as usize,
            Instruction {
                is_jumpdest,
                code,
                source,
                generated,
                variables,
            },
        );
    }
    let instructions = Rc::new(instructions);
    let missing = Rc::new(if explain {
        read_missing(
            &output.json("ethdebug_missing_pointers.json"),
            contract,
            &main_id,
        )
    } else {
        Missing::new()
    });

    let data: Vec<Vec<u8>> = calls
        .iter()
        .map(|(signature, arguments)| {
            if signature.is_empty() {
                Vec::new()
            } else {
                let words: Vec<U256> = arguments.iter().map(|&word| U256::from(word)).collect();
                call_data(signature, &words)
            }
        })
        .collect();
    let execution = execute(&init, &runtime, &data);
    // The public functions do not return their result to the caller, so the
    // fixtures with named values keep it in the first storage slot.
    let stored = execution
        .storage
        .get(&U256::ZERO)
        .copied()
        .unwrap_or_default();
    execution
        .calls
        .into_iter()
        .map(|steps| Run {
            text: text.to_owned(),
            instructions: Rc::clone(&instructions),
            missing: Rc::clone(&missing),
            main: source_number(&main_id),
            steps,
            stored,
        })
        .collect()
}

/// Compiles the fixture, deploys the contract and calls its `main()`.
fn run(fixture: &str, contract: &str) -> Run {
    let [run] = <[Run; 1]>::try_from(run_calls(fixture, contract, &[("main()", &[])]))
        .unwrap_or_else(|_| unreachable!());
    run
}

/// A variable of the fixture, which two declarations of one name tell apart.
type Ident = (String, u64);

/// A pointer that a context advertised, decoded at one step.
struct Observation {
    /// The step before which the context was read.
    step: usize,
    ident: Ident,
    word: U256,
    from_jumpdest: bool,
    is_virtual: bool,
}

/// Everything that the evaluation of one run found.
struct Evaluation {
    observations: Vec<Observation>,
    /// Steps at which a stack or virtual pointer was evaluated, and pointers evaluated.
    steps_with_pointers: usize,
    pointers: usize,
    virtual_pointers: usize,
    /// For each local, the steps before which its context lists it.
    listed: BTreeMap<Ident, BTreeSet<usize>>,
    problems: Vec<String>,
}

/// Expected byte width for a one-word elementary type label.
fn width_of_label(label: &str) -> Option<usize> {
    match label {
        "bool" | "uint8" | "int8" => Some(1),
        "uint16" | "int16" => Some(2),
        "uint32" | "int32" => Some(4),
        "uint64" | "int64" => Some(8),
        "uint128" | "int128" => Some(16),
        "address" => Some(20),
        "word" | "uint256" | "int256" | "bytes32" => Some(32),
        _ => None,
    }
}

/// Parses a width-bearing `0x`-prefixed even-digit hex literal into its bytes.
fn eval_virtual_bytes(
    expression: &str,
    offset: Option<u64>,
    length: Option<u64>,
) -> Result<Vec<u8>, String> {
    let Some(hex) = expression.strip_prefix("0x") else {
        return Err(format!(
            "virtual expression `{expression}` lacks `0x` prefix"
        ));
    };
    if hex.is_empty()
        || !hex.len().is_multiple_of(2)
        || !hex.bytes().all(|byte| byte.is_ascii_hexdigit())
    {
        return Err(format!(
            "virtual expression `{expression}` is not a width-bearing even-digit hex literal"
        ));
    }
    let mut raw = Vec::with_capacity(hex.len() / 2);
    for at in 0..hex.len() / 2 {
        let byte = u8::from_str_radix(&hex[2 * at..2 * at + 2], 16)
            .map_err(|err| format!("virtual expression `{expression}`: {err}"))?;
        raw.push(byte);
    }
    let off = offset.unwrap_or(0) as usize;
    let len = length.map_or_else(|| raw.len().saturating_sub(off), |n| n as usize);
    if off + len > raw.len() || len == 0 {
        return Err(format!(
            "virtual fragment offset={off} length={len} exceeds expression width {}",
            raw.len()
        ));
    }
    Ok(raw[off..off + len].to_vec())
}

/// Decodes `bytes` per the type description (unsigned big-endian, or two's
/// complement sign-extended to 256 bits when signed) after verifying the byte
/// width matches the type label.
fn decode_typed_bytes(bytes: &[u8], ty: &TypeInfo) -> Result<U256, String> {
    if bytes.is_empty() || bytes.len() > 32 {
        return Err(format!("invalid pointer byte length {}", bytes.len()));
    }
    if let Some(label) = ty.label.as_deref()
        && let Some(expected) = width_of_label(label)
        && bytes.len() != expected
    {
        return Err(format!(
            "type `{label}` requires {expected} bytes, pointer names {} bytes",
            bytes.len()
        ));
    }
    let value = U256::from_be_slice(bytes);
    if ty.kind.as_deref() == Some("bool") && value > U256::from(1u8) {
        return Err(format!("bool value {value} is not 0 or 1"));
    }
    if ty.kind.as_deref() == Some("number") && ty.signed && bytes[0] & 0x80 != 0 {
        if bytes.len() == 32 {
            Ok(value)
        } else {
            let modulus = U256::from(1u8) << (8 * bytes.len());
            Ok(U256::ZERO.wrapping_sub(modulus.wrapping_sub(value)))
        }
    } else {
        Ok(value)
    }
}

/// Evaluates every stack and virtual pointer of the context that holds before each step.
fn evaluate(run: &Run) -> Evaluation {
    let mut evaluation = Evaluation {
        observations: Vec::new(),
        steps_with_pointers: 0,
        pointers: 0,
        virtual_pointers: 0,
        listed: BTreeMap::new(),
        problems: Vec::new(),
    };
    for step in 1..run.steps.len() {
        let before = &run.steps[step - 1];
        let Some(instruction) = run.instructions.get(&before.pc) else {
            continue;
        };
        let stack = &run.steps[step].stack;
        let mut evaluated = false;
        for variable in &instruction.variables {
            if !variable.local {
                continue;
            }
            let ident = variable
                .declaration
                .map(|declaration| (variable.name.clone(), declaration));
            if let Some(ident) = &ident {
                evaluation
                    .listed
                    .entry(ident.clone())
                    .or_default()
                    .insert(step);
            }
            let Some(location) = &variable.location else {
                continue;
            };
            evaluated = true;
            evaluation.pointers += 1;
            let (is_virtual, bytes) = match location {
                PointerLocation::Stack {
                    slot,
                    offset,
                    length,
                } => {
                    // 1. The slot is on the stack. Slot 0 is the top.
                    let Some(at) = stack.len().checked_sub(1 + *slot as usize) else {
                        evaluation.problems.push(format!(
                            "step {step}: `{}` is at slot {slot}, but the stack has {} words",
                            variable.name,
                            stack.len()
                        ));
                        continue;
                    };
                    let raw = stack[at].to_be_bytes::<32>();
                    let off = offset.unwrap_or(0) as usize;
                    let len = length.map_or_else(|| 32usize.saturating_sub(off), |n| n as usize);
                    if off + len > 32 || len == 0 {
                        evaluation.problems.push(format!(
                            "step {step}: `{}` has invalid stack byte range {off}..{}",
                            variable.name,
                            off + len
                        ));
                        continue;
                    }
                    if let Some(label) = variable.ty.label.as_deref()
                        && let Some(expected) = width_of_label(label)
                    {
                        let shape_ok = if expected == 32 {
                            offset.is_none() && length.is_none()
                        } else {
                            *offset == Some((32 - expected) as u64)
                                && *length == Some(expected as u64)
                        };
                        if !shape_ok {
                            evaluation.problems.push(format!(
                                "step {step}: `{}` (`{label}`) stack pointer has offset={offset:?} length={length:?}, expected {}",
                                variable.name,
                                if expected == 32 {
                                    "no offset/length".to_owned()
                                } else {
                                    format!("offset={} length={expected}", 32 - expected)
                                }
                            ));
                            continue;
                        }
                    }
                    (false, raw[off..off + len].to_vec())
                }
                PointerLocation::Virtual {
                    expression,
                    offset,
                    length,
                } => {
                    evaluation.virtual_pointers += 1;
                    match eval_virtual_bytes(expression, *offset, *length) {
                        Ok(bytes) => (true, bytes),
                        Err(reason) => {
                            evaluation
                                .problems
                                .push(format!("step {step}: `{}`: {reason}", variable.name));
                            continue;
                        }
                    }
                }
            };
            let word = match decode_typed_bytes(&bytes, &variable.ty) {
                Ok(word) => word,
                Err(reason) => {
                    evaluation
                        .problems
                        .push(format!("step {step}: `{}`: {reason}", variable.name));
                    continue;
                }
            };
            if let Some(ident) = ident {
                evaluation.observations.push(Observation {
                    step,
                    ident,
                    word,
                    from_jumpdest: instruction.is_jumpdest && instruction.code.is_none(),
                    is_virtual,
                });
            }
        }
        evaluation.steps_with_pointers += usize::from(evaluated);
    }
    evaluation
}

/// The byte range of `needle` in `text`, which must occur once.
fn span(text: &str, needle: &str) -> (u64, u64) {
    let start = text.find(needle).unwrap_or_else(|| panic!("`{needle}`"));
    assert_eq!(text.matches(needle).count(), 1, "`{needle}` is not unique");
    (start as u64, (start + needle.len()) as u64)
}

/// The text of a function from `header` to the brace that closes it.
fn function_span(text: &str, header: &str) -> (u64, u64) {
    let start = text.find(header).unwrap_or_else(|| panic!("`{header}`"));
    let open = start + text[start..].find('{').unwrap();
    let mut depth = 0;
    for (at, byte) in text[open..].bytes().enumerate() {
        match byte {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return (start as u64, (open + at + 1) as u64);
                }
            }
            _ => {}
        }
    }
    panic!("`{header}` is not closed");
}

fn within(code: Option<(u64, u64)>, (start, end): (u64, u64)) -> bool {
    code.is_some_and(|(offset, length)| start <= offset && offset + length <= end)
}

/// The spans of the statements in `function` that assign to the variable called
/// `name`: `let name ...;` and `name = ...;`, and the update of a `for`.
fn assignments(text: &str, function: (u64, u64), name: &str) -> Vec<(u64, u64)> {
    let body = &text[function.0 as usize..function.1 as usize];
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut found = Vec::new();
    for (at, _) in body.match_indices(name) {
        let before = body[..at].bytes().next_back();
        let after = &body[at + name.len()..];
        if before.is_some_and(is_word) || after.bytes().next().is_some_and(is_word) {
            continue;
        }
        let (start, yul) = if body[..at].ends_with("let ") {
            (at - 4, after.starts_with(" := "))
        } else if after.starts_with(" = ") {
            (at, false)
        } else if after.starts_with(" := ") {
            (at, true)
        } else {
            continue;
        };
        // To the `;` or the `)` that closes the header of a `for`, or to the
        // end of the line / `}` for an inline assembly assignment.
        let mut depth = 0;
        let mut end = body.len();
        for (offset, byte) in body[at..].bytes().enumerate() {
            match byte {
                b'(' => depth += 1,
                b')' if depth == 0 => {
                    end = at + offset;
                    break;
                }
                b')' => depth -= 1,
                b';' if depth == 0 && !yul => {
                    end = at + offset + 1;
                    break;
                }
                b'\n' | b'}' if depth == 0 && yul => {
                    end = at + offset;
                    break;
                }
                _ => {}
            }
        }
        found.push((function.0 + start as u64, function.0 + end as u64));
    }
    found
}

/// Property 2: between two observations of a variable the word changes only if
/// an opcode of an assignment to it ran in between, or a zero-instruction
/// assignment to it lies in source order between the two steps.
fn check_assignments(
    run: &Run,
    evaluation: &Evaluation,
    function: (u64, u64),
    problems: &mut Vec<String>,
) -> usize {
    let mut checked = 0;
    let idents: BTreeSet<Ident> = evaluation
        .observations
        .iter()
        .filter(|observation| (function.0..function.1).contains(&observation.ident.1))
        .map(|observation| observation.ident.clone())
        .collect();
    for ident in idents {
        let spans = assignments(&run.text, function, &ident.0);
        // The steps whose opcode belongs to an assignment to the variable.
        let assigning: Vec<usize> = (0..run.steps.len())
            .filter(|&step| {
                run.instructions
                    .get(&run.steps[step].pc)
                    .is_some_and(|instruction| {
                        spans.iter().any(|&span| within(instruction.code, span))
                    })
            })
            .collect();
        // Reassignment spans (not `let` declarations) for this variable that
        // emitted zero opcodes in the compiled runtime (for instance
        // `x = uint256(99);`, `x = y;`, or `assembly { w := 25 }`).
        let zero_inst_spans: Vec<(u64, u64)> = spans
            .iter()
            .copied()
            .filter(|&(start, end)| {
                start >= ident.1
                    && !run.text[start as usize..end as usize].starts_with("let ")
                    && !run
                        .instructions
                        .values()
                        .any(|instruction| within(instruction.code, (start, end)))
            })
            .collect();
        let code_in_fn = |step: usize| -> Option<(u64, u64)> {
            run.instructions
                .get(&run.steps[step].pc)
                .and_then(|instruction| instruction.code)
                .filter(|&code| within(Some(code), function))
        };
        let mut previous: Option<&Observation> = None;
        for observation in evaluation.observations.iter().filter(|o| o.ident == ident) {
            if let Some(before) = previous.filter(|before| before.word != observation.word) {
                // The context read before step `n` is that of the opcode of
                // step `n - 1`: the opcodes in between are those of the steps
                // `before.step ..= observation.step - 1`.
                let ran = assigning
                    .iter()
                    .any(|&step| before.step <= step && step < observation.step);
                let stayed_in_fn = (before.step..observation.step).all(|step| {
                    run.instructions
                        .get(&run.steps[step].pc)
                        .and_then(|instruction| instruction.code)
                        .is_none_or(|code| within(Some(code), function))
                });
                let zero_inst = if !ran && stayed_in_fn && !zero_inst_spans.is_empty() {
                    let prev_end = (0..before.step)
                        .rev()
                        .find_map(code_in_fn)
                        .map(|(off, len)| off + len);
                    let next_start = (observation.step..run.steps.len())
                        .find_map(code_in_fn)
                        .map(|(off, _)| off);
                    match (prev_end, next_start) {
                        (Some(prev_end), Some(next_start)) if prev_end <= next_start => {
                            let between = &run.text[prev_end as usize..next_start as usize];
                            let straight_line = !between.contains("if (")
                                && !between.contains("else")
                                && !between.contains("match (")
                                && !between.contains("for (")
                                && !between.contains("switch ");
                            straight_line
                                && zero_inst_spans.iter().any(|&(a_start, a_end)| {
                                    prev_end <= a_start && a_end <= next_start
                                })
                        }
                        _ => false,
                    }
                } else {
                    false
                };
                if !ran && !zero_inst {
                    problems.push(format!(
                        "`{}`: the word changed from {} to {} between steps {} and {} without an assignment",
                        ident.0, before.word, observation.word, before.step, observation.step
                    ));
                }
            }
            checked += usize::from(previous.is_some());
            previous = Some(observation);
        }
    }
    checked
}

/// What the checks of one run found: the problems, and the observations (by
/// index) whose word was compared with a value that the source requires.
struct Judge {
    problems: Vec<String>,
    compared: BTreeSet<usize>,
}

impl Judge {
    fn new(evaluation: &Evaluation) -> Self {
        Judge {
            problems: evaluation.problems.clone(),
            compared: BTreeSet::new(),
        }
    }

    /// Judges the observations of `ident` at steps whose preceding opcode is
    /// inside `statement`: every word must be one of `allowed`, and every word
    /// of `required` must occur. Without `required` the variable need not be
    /// located at all.
    fn expect(
        &mut self,
        what: &str,
        (run, evaluation): (&Run, &Evaluation),
        ident: &Ident,
        statement: (u64, u64),
        allowed: &BTreeSet<U256>,
        required: &BTreeSet<U256>,
    ) {
        let indices = observed(run, evaluation, ident, statement);
        let found: BTreeSet<U256> = indices
            .iter()
            .map(|&at| evaluation.observations[at].word)
            .collect();
        self.compared.extend(indices);
        if !found.is_subset(allowed) {
            self.problems.push(format!(
                "{what}: words {found:?} are not within {allowed:?}"
            ));
        }
        for value in required {
            if !found.contains(value) {
                self.problems
                    .push(format!("{what}: the word {value} was never located"));
            }
        }
    }

    /// Judges one observation against the words it may hold.
    fn expect_one(&mut self, what: &str, at: usize, word: U256, allowed: &[u64]) {
        self.compared.insert(at);
        if !allowed.iter().any(|&value| U256::from(value) == word) {
            self.problems
                .push(format!("{what}: holds {word}, expected one of {allowed:?}"));
        }
    }
}

/// The observations (indices into `evaluation.observations`) of `ident` at
/// steps whose preceding opcode is inside `statement` (or, for an unmapped
/// block-head `JUMPDEST`, whose next executed opcode is inside `statement`).
/// When `statement` covers the whole file, every observation of `ident` is
/// included regardless of whether its opcode has a `code` context.
fn observed(
    run: &Run,
    evaluation: &Evaluation,
    ident: &Ident,
    statement: (u64, u64),
) -> Vec<usize> {
    let whole_file = statement == (0, run.text.len() as u64);
    evaluation
        .observations
        .iter()
        .enumerate()
        .filter(|(_, observation)| {
            if observation.ident != *ident {
                return false;
            }
            if whole_file {
                return true;
            }
            let Some(instruction) = run.instructions.get(&run.steps[observation.step - 1].pc)
            else {
                return false;
            };
            if within(instruction.code, statement) {
                return true;
            }
            instruction.is_jumpdest
                && instruction.code.is_none()
                && within(
                    run.instructions
                        .get(&run.steps[observation.step].pc)
                        .and_then(|next| next.code),
                    statement,
                )
        })
        .map(|(at, _)| at)
        .collect()
}

fn set(values: &[u64]) -> BTreeSet<U256> {
    values.iter().map(|&value| U256::from(value)).collect()
}

fn neg(magnitude: u64) -> U256 {
    U256::ZERO.wrapping_sub(U256::from(magnitude))
}

/// The local called `name` that is declared inside `function`.
fn local(evaluation: &Evaluation, name: &str, function: (u64, u64)) -> Ident {
    let found: Vec<&Ident> = evaluation
        .listed
        .keys()
        .filter(|(listed, at)| listed == name && (function.0..function.1).contains(at))
        .collect();
    assert_eq!(found.len(), 1, "`{name}` in {function:?}: {found:?}");
    found[0].clone()
}

/// Steps before which a context of the function's own statements was read, and
/// how many of them list and locate `ident`.
fn share(
    run: &Run,
    evaluation: &Evaluation,
    ident: &Ident,
    function: (u64, u64),
) -> (usize, usize, usize) {
    let inside: BTreeSet<usize> = (1..run.steps.len())
        .filter(|&step| {
            within(
                run.instructions
                    .get(&run.steps[step - 1].pc)
                    .and_then(|instruction| instruction.code),
                function,
            )
        })
        .collect();
    let listed = evaluation.listed.get(ident).map_or(0, |steps| {
        steps.iter().filter(|step| inside.contains(step)).count()
    });
    let located = evaluation
        .observations
        .iter()
        .filter(|o| o.ident == *ident && inside.contains(&o.step))
        .count();
    (inside.len(), listed, located)
}

/// The summary of one run, printed with `--nocapture`: the executed steps, the
/// pointers evaluated, how many of them are of locals that the fixture's own
/// file declares and how many of those had their word compared with a value
/// that the source requires, the problems, and for each named local the steps
/// inside its function and the steps with a location.
fn report(
    label: &str,
    run: &Run,
    evaluation: &Evaluation,
    judge: &Judge,
    shares: &[(&str, Ident, (u64, u64))],
) {
    let fixture_virtual = evaluation
        .observations
        .iter()
        .filter(|obs| obs.is_virtual)
        .count();
    let fixture_jumpdest = evaluation
        .observations
        .iter()
        .filter(|obs| obs.from_jumpdest)
        .count();
    println!(
        "{label}: {} executed steps, {} steps with a pointer, {} pointers evaluated ({} virtual), {} of them of locals of the fixture ({} virtual, {} at block-head JUMPDEST), {} of those compared with a required value, {} problems",
        run.steps.len(),
        evaluation.steps_with_pointers,
        evaluation.pointers,
        evaluation.virtual_pointers,
        evaluation.observations.len(),
        fixture_virtual,
        fixture_jumpdest,
        judge.compared.len(),
        judge.problems.len()
    );
    for (name, ident, function) in shares {
        let (inside, listed, located) = share(run, evaluation, ident, *function);
        println!(
            "{label}: `{name}`: {located} of {inside} steps inside its function have a location ({:.1}%), {located} of {listed} steps that list it ({:.1}%)",
            100.0 * located as f64 / inside.max(1) as f64,
            100.0 * located as f64 / listed.max(1) as f64
        );
    }
}

fn finish(judge: &Judge) {
    assert!(
        judge.problems.is_empty(),
        "{} problems:\n{}",
        judge.problems.len(),
        judge.problems.join("\n")
    );
}

#[test]
fn stack_locations_of_the_storage_fields_fixture_match_the_running_code() {
    let run = run("storage-fields", "StorageFields");
    // `count = f(uint256(0))`, and `f` returns the second `total`.
    assert_eq!(run.stored, U256::from(17));
    let evaluation = evaluate(&run);
    let text = &run.text;
    let main = function_span(text, "function main()");
    let ident = |needle: &str, shift: usize| -> Ident {
        let at = text.find(needle).unwrap_or_else(|| panic!("`{needle}`")) + shift;
        ("total".to_owned(), at as u64)
    };
    let first = ident("let total: uint256 = count", 4);
    let second = ident("let total: uint256 = total + uint256(1);", 4);
    let first_let = span(text, "let total: uint256 = count + uint256(10);");
    let reassignment = span(text, "total = total + bonus;");
    let second_let = span(text, "let total: uint256 = total + uint256(1);");
    let final_return = span(text, "return count;");
    let everywhere = (0, text.len() as u64);
    let context = (&run, &evaluation);

    // 3. The values the source requires: with `count` 1, the first `total` is 11,
    //    then 16 after the reassignment in the taken branch and at the join, and
    //    the second is 17.
    let mut judge = Judge::new(&evaluation);
    judge.expect(
        "first `total` after its `let`",
        context,
        &first,
        first_let,
        &set(&[11]),
        &set(&[11]),
    );
    judge.expect(
        "first `total` at the reassignment",
        context,
        &first,
        reassignment,
        &set(&[11, 16]),
        &set(&[16]),
    );
    judge.expect(
        "first `total` at the join",
        context,
        &first,
        second_let,
        &set(&[16]),
        &set(&[16]),
    );
    judge.expect(
        "second `total` after its `let`",
        context,
        &second,
        second_let,
        &set(&[17]),
        &set(&[17]),
    );
    judge.expect(
        "first `total` everywhere",
        context,
        &first,
        everywhere,
        &set(&[11, 16]),
        &set(&[11, 16]),
    );
    judge.expect(
        "second `total` everywhere",
        context,
        &second,
        everywhere,
        &set(&[17]),
        &set(&[17]),
    );
    // The second `total` was consumed by the call that returns `count`: its
    // value is not on the stack at the final return, though another word that
    // equals 17 is. No pointer for either `total` may be advertised there.
    for ident in [&first, &second] {
        let found = observed(&run, &evaluation, ident, final_return);
        if !found.is_empty() {
            judge.problems.push(format!(
                "`total` has a location at the final return: {} pointers",
                found.len()
            ));
        }
    }

    // The binders of a pattern, the parameter of a lambda and a local that
    // assembly assigns. `extent` runs once, on `Shape.Seg(1, 17)`; the lambda
    // runs once, on 0; `caller` runs once, and its result is the caller of the
    // transaction, which no other word of the run equals.
    let extent = function_span(text, "function extent(");
    let lambda = function_span(text, "lam (v");
    let caller = function_span(text, "function caller()");
    let lo = local(&evaluation, "lo", extent);
    let hi = local(&evaluation, "hi", extent);
    let v = local(&evaluation, "v", lambda);
    let res = local(&evaluation, "res", caller);
    let bonus = local(&evaluation, "bonus", main);
    let w = local(&evaluation, "w", main);
    let flag = local(&evaluation, "flag", main);
    let width = local(&evaluation, "width", main);
    let caller_word = U256::from_be_slice(CALLER.as_slice());
    let only = |word: U256| BTreeSet::from([word]);
    judge.expect("`lo`", context, &lo, everywhere, &set(&[1]), &set(&[1]));
    judge.expect("`hi`", context, &hi, everywhere, &set(&[17]), &set(&[17]));
    judge.expect("`v`", context, &v, everywhere, &set(&[0]), &set(&[0]));
    judge.expect(
        "`bonus`",
        context,
        &bonus,
        everywhere,
        &set(&[5]),
        &set(&[5]),
    );
    // Dead-value locals in `main` (L2): each is read nowhere after its `let`,
    // yet remains physically on the stack briefly before being popped.
    judge.expect("`w`", context, &w, everywhere, &set(&[17]), &set(&[17]));
    judge.expect("`flag`", context, &flag, everywhere, &set(&[1]), &set(&[1]));
    judge.expect(
        "`width`",
        context,
        &width,
        everywhere,
        &set(&[16]),
        &set(&[16]),
    );
    // `res` is declared without an initializer (`let res: word;`), so it must
    // never be advertised as 0 before `res := caller()` runs.
    judge.expect(
        "`res` everywhere",
        context,
        &res,
        everywhere,
        &only(caller_word),
        &only(caller_word),
    );
    let assigned = span(text, "res := caller()");
    judge.expect(
        "`res` once assigned",
        context,
        &res,
        assigned,
        &only(caller_word),
        &only(caller_word),
    );
    let jumpdest_compared = judge
        .compared
        .iter()
        .filter(|&&at| evaluation.observations[at].from_jumpdest)
        .count();
    assert!(
        jumpdest_compared > 0,
        "storage-fields must compare block-head JUMPDEST observations"
    );

    // 2. A word changes only at an assignment.
    let checked = check_assignments(&run, &evaluation, main, &mut judge.problems);
    report(
        "storage-fields",
        &run,
        &evaluation,
        &judge,
        &[
            ("total (first)", first, main),
            ("total (second)", second, main),
            ("lo", lo, extent),
            ("hi", hi, extent),
            ("v", v, lambda),
            ("res", res, caller),
        ],
    );
    println!("storage-fields: {checked} pairs of observations compared");
    assert!(checked > 0);
    finish(&judge);
}

/// The iteration of `acc = acc + a;` that each step belongs to: `None` before
/// the statement was first entered, otherwise the number of entries so far, minus
/// one. The statement is entered at its first opcode.
fn iterations(run: &Run, update: (u64, u64)) -> Vec<Option<usize>> {
    let entry = run
        .instructions
        .iter()
        .filter(|(_, instruction)| within(instruction.code, update))
        .map(|(&pc, _)| pc)
        .min()
        .expect("the update has code");
    let mut entered = 0usize;
    let iteration: Vec<Option<usize>> = run
        .steps
        .iter()
        .map(|step| {
            if step.pc == entry {
                entered += 1;
            }
            entered.checked_sub(1)
        })
        .collect();
    assert_eq!(entered, 4, "the loop runs four times");
    iteration
}

#[test]
fn stack_locations_of_parameters_and_a_loop_accumulator_match_the_running_code() {
    let run = run("stack-values", "StackValues");
    // mix(3, 4) is 12, keep(5) is 105_005, dup_copies(5, 7) is 44,
    // dead_tail(5) is 35, branch_heads(5, 8) is 35, const_locals(5) is 173,
    // narrow_and_signed(5) is 13_439, uninit_branch(5) is 6, yul_shadow(5) is 112,
    // lambda_scope(5) is 106, inline_boundary(5) is 49, zero_inst_reassign(5) is 151,
    // asm_uninit(5) is 5, for_shadow(5) is 127.
    assert_eq!(
        run.stored,
        U256::from(12 + 105_005 + 44 + 35 + 35 + 173 + 13_439 + 6 + 112 + 106 + 49 + 151 + 5 + 127)
    );
    let evaluation = evaluate(&run);
    assert!(
        evaluation.virtual_pointers > 0,
        "constant locals must produce virtual pointers"
    );
    let text = &run.text;
    let mix = function_span(text, "function mix(");
    let keep = function_span(text, "function keep(");
    let dup_copies = function_span(text, "function dup_copies(");
    let dead_tail = function_span(text, "function dead_tail(");
    let branch_heads = function_span(text, "function branch_heads(");
    let const_locals = function_span(text, "function const_locals(");
    let narrow_and_signed = function_span(text, "function narrow_and_signed(");
    let uninit_branch = function_span(text, "function uninit_branch(");
    let yul_shadow = function_span(text, "function yul_shadow(");
    let lambda_scope = function_span(text, "function lambda_scope(");
    let inlined_helper = function_span(text, "function inlined_helper(");
    let inline_boundary = function_span(text, "function inline_boundary(");
    let zero_inst_reassign = function_span(text, "function zero_inst_reassign(");
    let asm_uninit = function_span(text, "function asm_uninit(");
    let for_shadow = function_span(text, "function for_shadow(");
    let ident = |name: &str, needle: &str, shift: usize| -> Ident {
        let at = text.find(needle).unwrap() + shift;
        assert_eq!(&text[at..at + name.len()], name);
        (name.to_owned(), at as u64)
    };
    let a = ident("a", "(a: uint256", 1);
    let b = ident("b", "b: uint256)", 0);
    let acc = ident("acc", "let acc", 4);
    let i = ident("i", "let i: uint256", 4);
    let update = span(text, "acc = acc + a;");
    let counter_update = span(text, "i = i + uint256(1)");
    let context = (&run, &evaluation);
    let everywhere = (0, text.len() as u64);

    let mut judge = Judge::new(&evaluation);
    // The parameters never change: every location holds the argument, and each
    // is located.
    for (name, ident, argument) in [("a", &a, 3u64), ("b", &b, 4)] {
        judge.expect(
            &format!("parameter `{name}`"),
            context,
            ident,
            everywhere,
            &set(&[argument]),
            &set(&[argument]),
        );
    }

    // In iteration `n` of the loop (counted from the first opcode of
    // `acc = acc + a;` to the one before the next entry), `acc` is 3n inside
    // that statement before it completes and 3(n + 1) once it has, and `i` is
    // `n` inside it and from the update on `n + 1`. Before the first iteration
    // both are 0. The update `i = i + 1` is the one statement in which `i` goes
    // from `n` to `n + 1`.
    let iteration = iterations(&run, update);
    let mut located_in_iteration = [0usize; 4];
    let mut steps_in_iteration = [0usize; 4];
    for step in 1..run.steps.len() {
        let inside = within(
            run.instructions
                .get(&run.steps[step - 1].pc)
                .and_then(|instruction| instruction.code),
            update,
        );
        if inside && let Some(n) = iteration[step - 1] {
            steps_in_iteration[n] += 1;
        }
    }
    for (at, observation) in evaluation.observations.iter().enumerate() {
        if observation.ident != acc && observation.ident != i {
            continue;
        }
        let code = run
            .instructions
            .get(&run.steps[observation.step - 1].pc)
            .and_then(|instruction| instruction.code);
        let n = iteration[observation.step - 1];
        let (inside_update, inside_counter) = (within(code, update), within(code, counter_update));
        let (what, allowed): (String, Vec<u64>) = if observation.ident == acc {
            let allowed = match n {
                Some(n) if inside_update => vec![3 * n as u64, 3 * (n as u64 + 1)],
                Some(n) => vec![3 * (n as u64 + 1)],
                None => vec![0],
            };
            if inside_update && let Some(n) = n {
                located_in_iteration[n] += 1;
            }
            (
                format!("`acc` at step {} (iteration {n:?})", observation.step),
                allowed,
            )
        } else {
            let allowed = match n {
                Some(n) if inside_update => vec![n as u64],
                Some(n) if inside_counter => vec![n as u64, n as u64 + 1],
                Some(n) => vec![n as u64 + 1],
                None => vec![0],
            };
            (
                format!("`i` at step {} (iteration {n:?})", observation.step),
                allowed,
            )
        };
        judge.expect_one(&what, at, observation.word, &allowed);
    }
    println!(
        "stack-values: `acc` in `acc = acc + a;` has a location at {located_in_iteration:?} of {steps_in_iteration:?} steps per iteration"
    );
    if located_in_iteration.contains(&0) {
        judge
            .problems
            .push("an iteration of the loop has no location for `acc`".to_owned());
    }
    // The counter is located in every iteration, not only in the body.
    for n in 0..4 {
        let located = evaluation
            .observations
            .iter()
            .filter(|o| o.ident == i && iteration[o.step - 1] == Some(n))
            .count();
        if located == 0 {
            judge
                .problems
                .push(format!("`i` has no location in iteration {n}"));
        }
    }

    // The share of the steps inside the whole loop (header, body and update)
    // at which the accumulator has a location.
    let the_loop = function_span(text, "for (let i");
    let (in_loop, _, located_in_loop) = share(&run, &evaluation, &acc, the_loop);
    println!(
        "stack-values: `acc` has a location at {located_in_loop} of {in_loop} steps inside the loop"
    );
    if located_in_loop == 0 {
        judge
            .problems
            .push("`acc` has no location inside the loop".to_owned());
    }

    // A value that stays on the stack after the variable that held it was
    // assigned again. `y` holds the old value of `x` for good, so the word 5
    // stays on the stack with the labels of both `(y, 5)` and `(x, 5)`. Before
    // `x = x + 100;` completes, `x` is 5; once it has run, including at the
    // return statement, `x` is 105 and never the old word 5.
    let p = local(&evaluation, "p", keep);
    let x = local(&evaluation, "x", keep);
    let y = local(&evaluation, "y", keep);
    let keep_reassign = span(text, "x = x + uint256(100);");
    let keep_return = span(text, "return x * uint256(1000) + y;");
    judge.expect(
        "parameter `p`",
        context,
        &p,
        everywhere,
        &set(&[5]),
        &set(&[5]),
    );
    judge.expect("`y`", context, &y, everywhere, &set(&[5]), &set(&[5]));
    judge.expect(
        "`x` at reassignment",
        context,
        &x,
        keep_reassign,
        &set(&[5, 105]),
        &set(&[5]),
    );
    judge.expect(
        "`x` everywhere",
        context,
        &x,
        everywhere,
        &set(&[5, 105]),
        &set(&[5, 105]),
    );
    judge.expect(
        "`x` at the return",
        context,
        &x,
        keep_return,
        &set(&[105]),
        &set(&[105]),
    );

    // Repeated `DUP`s of parameters and locals on the stack: every copy of one
    // backend value must agree on the value, including across reassignment of
    // `first`.
    let u = local(&evaluation, "u", dup_copies);
    let v = local(&evaluation, "v", dup_copies);
    let first = local(&evaluation, "first", dup_copies);
    let second = local(&evaluation, "second", dup_copies);
    let dup_reassign = span(text, "first = second + first;");
    let dup_return = span(text, "return first + u + v;");
    judge.expect("`u`", context, &u, everywhere, &set(&[5]), &set(&[5]));
    judge.expect("`v`", context, &v, everywhere, &set(&[7]), &set(&[7]));
    judge.expect(
        "`second`",
        context,
        &second,
        everywhere,
        &set(&[22]),
        &set(&[22]),
    );
    judge.expect(
        "`first` everywhere",
        context,
        &first,
        everywhere,
        &set(&[10, 32]),
        &set(&[10, 32]),
    );
    judge.expect(
        "`first` at reassignment",
        context,
        &first,
        dup_reassign,
        &set(&[10, 32]),
        &set(&[32]),
    );
    judge.expect(
        "`first` at return",
        context,
        &first,
        dup_return,
        &set(&[32]),
        &set(&[32]),
    );

    // A local that remains in scope after its last read (`stale`), alongside a
    // local reassigned after its old value's last read (`live`): dead words on
    // the stack must keep their current value and never surface as a reassigned
    // local's old value.
    let k = local(&evaluation, "k", dead_tail);
    let stale = local(&evaluation, "stale", dead_tail);
    let live = local(&evaluation, "live", dead_tail);
    let extra = local(&evaluation, "extra", dead_tail);
    let live_reassign = span(text, "live = extra + k;");
    let dead_return = span(text, "return live + extra;");
    judge.expect("`k`", context, &k, everywhere, &set(&[5]), &set(&[5]));
    judge.expect(
        "`stale`",
        context,
        &stale,
        everywhere,
        &set(&[12]),
        &set(&[12]),
    );
    judge.expect(
        "`extra`",
        context,
        &extra,
        everywhere,
        &set(&[15]),
        &set(&[15]),
    );
    judge.expect(
        "`live` everywhere",
        context,
        &live,
        everywhere,
        &set(&[13, 20]),
        &set(&[13, 20]),
    );
    judge.expect(
        "`live` at reassignment",
        context,
        &live,
        live_reassign,
        &set(&[13, 20]),
        &set(&[20]),
    );
    judge.expect(
        "`live` at return",
        context,
        &live,
        dead_return,
        &set(&[20]),
        &set(&[20]),
    );

    // Entry, taken, fallthrough and join block-head JUMPDESTs with live
    // parameters and reassigned locals.
    let bx = local(&evaluation, "x", branch_heads);
    let by = local(&evaluation, "y", branch_heads);
    let out = local(&evaluation, "out", branch_heads);
    let diff = local(&evaluation, "diff", branch_heads);
    let bump = local(&evaluation, "bump", branch_heads);
    let branch_return = span(text, "return out + x + y;");
    judge.expect(
        "`branch_heads` `x`",
        context,
        &bx,
        everywhere,
        &set(&[5]),
        &set(&[5]),
    );
    judge.expect(
        "`branch_heads` `y`",
        context,
        &by,
        everywhere,
        &set(&[8]),
        &set(&[8]),
    );
    judge.expect("`diff`", context, &diff, everywhere, &set(&[3]), &set(&[3]));
    judge.expect("`bump`", context, &bump, everywhere, &set(&[6]), &set(&[6]));
    judge.expect(
        "`out` everywhere",
        context,
        &out,
        everywhere,
        &set(&[13, 16, 22]),
        &set(&[13, 16, 22]),
    );
    judge.expect(
        "`out` at return",
        context,
        &out,
        branch_return,
        &set(&[22]),
        &set(&[22]),
    );

    // Constant locals (`fixed`, `flag`), uninitialized local (`uninit`, must
    // have no location before its assignment), and constant locals reassigned
    // unconditionally (`asm_var`) and conditionally (`cond_var`) in inline
    // assembly.
    let ck = local(&evaluation, "k", const_locals);
    let fixed = local(&evaluation, "fixed", const_locals);
    let flag = local(&evaluation, "flag", const_locals);
    let uninit = local(&evaluation, "uninit", const_locals);
    let mid = local(&evaluation, "mid", const_locals);
    let asm_var = local(&evaluation, "asm_var", const_locals);
    let before_asm = local(&evaluation, "before_asm", const_locals);
    let cond_var = local(&evaluation, "cond_var", const_locals);
    let before_cond = local(&evaluation, "before_cond", const_locals);
    let mid_stmt = span(text, "let mid: uint256 = k + fixed;");
    let before_asm_stmt = span(text, "let before_asm: uint256 = mid + uint256(asm_var);");
    let before_cond_stmt = span(
        text,
        "let before_cond: uint256 = before_asm + uint256(cond_var);",
    );
    let const_return = span(
        text,
        "return uninit + before_cond + uint256(asm_var) + uint256(cond_var);",
    );
    judge.expect(
        "`const_locals` `k`",
        context,
        &ck,
        everywhere,
        &set(&[5]),
        &set(&[5]),
    );
    judge.expect(
        "`fixed`",
        context,
        &fixed,
        everywhere,
        &set(&[42]),
        &set(&[42]),
    );
    judge.expect("`flag`", context, &flag, everywhere, &set(&[1]), &set(&[1]));
    judge.expect("`mid`", context, &mid, everywhere, &set(&[47]), &set(&[47]));
    // `uninit` is declared before `mid_stmt` without an initializer and must
    // get no pointer during `mid_stmt`.
    let uninit_before = observed(&run, &evaluation, &uninit, mid_stmt);
    if !uninit_before.is_empty() {
        judge.problems.push(format!(
            "`uninit` has {} locations before initialization",
            uninit_before.len()
        ));
    }
    judge.expect(
        "`uninit` everywhere",
        context,
        &uninit,
        everywhere,
        &set(&[50]),
        &set(&[50]),
    );
    judge.expect(
        "`before_asm`",
        context,
        &before_asm,
        everywhere,
        &set(&[54]),
        &set(&[54]),
    );
    judge.expect(
        "`asm_var` before assembly",
        context,
        &asm_var,
        before_asm_stmt,
        &set(&[7]),
        &set(&[7]),
    );
    judge.expect(
        "`asm_var` at return",
        context,
        &asm_var,
        const_return,
        &set(&[25]),
        &set(&[25]),
    );
    judge.expect(
        "`asm_var` everywhere",
        context,
        &asm_var,
        everywhere,
        &set(&[7, 25]),
        &set(&[7, 25]),
    );
    judge.expect(
        "`before_cond`",
        context,
        &before_cond,
        everywhere,
        &set(&[63]),
        &set(&[63]),
    );
    judge.expect(
        "`cond_var` before conditional assembly",
        context,
        &cond_var,
        before_cond_stmt,
        &set(&[9]),
        &set(&[9]),
    );
    judge.expect(
        "`cond_var` at return",
        context,
        &cond_var,
        const_return,
        &set(&[35]),
        &set(&[35]),
    );
    judge.expect(
        "`cond_var` everywhere",
        context,
        &cond_var,
        everywhere,
        &set(&[9, 35]),
        &set(&[9, 35]),
    );

    // Block-head JUMPDEST observations must actually be compared in `branch_heads`.
    let branch_jumpdest_compared = judge
        .compared
        .iter()
        .filter(|&&at| {
            let obs = &evaluation.observations[at];
            obs.from_jumpdest && (branch_heads.0..branch_heads.1).contains(&obs.ident.1)
        })
        .count();
    println!(
        "stack-values: branch_heads JUMPDEST observations compared: {branch_jumpdest_compared}"
    );
    assert!(
        branch_jumpdest_compared > 0,
        "branch_heads must compare block-head JUMPDEST observations"
    );

    // Narrow unsigned, address, bool, and signed (negative) locals, both
    // compile-time constants (virtual) and runtime values (stack).
    let c_u8 = local(&evaluation, "c_u8", narrow_and_signed);
    let r_u8 = local(&evaluation, "r_u8", narrow_and_signed);
    let c_u128 = local(&evaluation, "c_u128", narrow_and_signed);
    let r_u128 = local(&evaluation, "r_u128", narrow_and_signed);
    let c_addr = local(&evaluation, "c_addr", narrow_and_signed);
    let r_addr = local(&evaluation, "r_addr", narrow_and_signed);
    let c_bool = local(&evaluation, "c_bool", narrow_and_signed);
    let r_bool = local(&evaluation, "r_bool", narrow_and_signed);
    let c_i8 = local(&evaluation, "c_i8", narrow_and_signed);
    let r_i8 = local(&evaluation, "r_i8", narrow_and_signed);
    let c_i256 = local(&evaluation, "c_i256", narrow_and_signed);
    let r_i256 = local(&evaluation, "r_i256", narrow_and_signed);
    let ssum = local(&evaluation, "ssum", narrow_and_signed);
    let only_u256 = |w: U256| BTreeSet::from([w]);
    judge.expect("`c_u8`", context, &c_u8, everywhere, &set(&[7]), &set(&[7]));
    judge.expect(
        "`r_u8`",
        context,
        &r_u8,
        everywhere,
        &set(&[12]),
        &set(&[12]),
    );
    judge.expect(
        "`c_u128`",
        context,
        &c_u128,
        everywhere,
        &set(&[0x1234]),
        &set(&[0x1234]),
    );
    judge.expect(
        "`r_u128`",
        context,
        &r_u128,
        everywhere,
        &set(&[0x1239]),
        &set(&[0x1239]),
    );
    judge.expect(
        "`c_addr`",
        context,
        &c_addr,
        everywhere,
        &set(&[0x1234]),
        &set(&[0x1234]),
    );
    judge.expect(
        "`r_addr`",
        context,
        &r_addr,
        everywhere,
        &set(&[0x1005]),
        &set(&[0x1005]),
    );
    judge.expect(
        "`c_bool`",
        context,
        &c_bool,
        everywhere,
        &set(&[1]),
        &set(&[1]),
    );
    judge.expect(
        "`r_bool`",
        context,
        &r_bool,
        everywhere,
        &set(&[1]),
        &set(&[1]),
    );
    judge.expect(
        "`c_i8`",
        context,
        &c_i8,
        everywhere,
        &only_u256(neg(5)),
        &only_u256(neg(5)),
    );
    judge.expect(
        "`r_i8`",
        context,
        &r_i8,
        everywhere,
        &only_u256(neg(10)),
        &only_u256(neg(10)),
    );
    judge.expect(
        "`c_i256`",
        context,
        &c_i256,
        everywhere,
        &only_u256(neg(256)),
        &only_u256(neg(256)),
    );
    judge.expect(
        "`r_i256`",
        context,
        &r_i256,
        everywhere,
        &only_u256(neg(261)),
        &only_u256(neg(261)),
    );
    judge.expect(
        "`ssum`",
        context,
        &ssum,
        everywhere,
        &only_u256(neg(271)),
        &only_u256(neg(271)),
    );
    for (name, id, want_virtual) in [
        ("c_u8", &c_u8, true),
        ("r_u8", &r_u8, false),
        ("c_u128", &c_u128, true),
        ("r_u128", &r_u128, false),
        ("c_addr", &c_addr, true),
        ("r_addr", &r_addr, false),
        ("c_bool", &c_bool, true),
        ("r_bool", &r_bool, false),
        ("c_i8", &c_i8, true),
        ("r_i8", &r_i8, false),
        ("c_i256", &c_i256, true),
        ("r_i256", &r_i256, false),
    ] {
        let obs = observed(&run, &evaluation, id, everywhere);
        if !obs
            .iter()
            .any(|&at| evaluation.observations[at].is_virtual == want_virtual)
        {
            judge.problems.push(format!(
                "narrow_and_signed `{name}` has no observation with is_virtual={want_virtual}"
            ));
        }
    }

    // Uninitialized local assigned only in the untaken `if` arm: neither `x`,
    // `copy`, nor `after_copy` (read after the `if` on the uninitialized path)
    // may get a pointer.
    let ub_x = local(&evaluation, "x", uninit_branch);
    let ub_copy = local(&evaluation, "copy", uninit_branch);
    let ub_after = local(&evaluation, "after_copy", uninit_branch);
    for (name, id) in [
        ("uninit_branch `x`", &ub_x),
        ("uninit_branch `copy`", &ub_copy),
        ("uninit_branch `after_copy`", &ub_after),
    ] {
        let found = observed(&run, &evaluation, id, everywhere);
        if !found.is_empty() {
            let words: Vec<U256> = found
                .iter()
                .map(|&at| evaluation.observations[at].word)
                .collect();
            judge.problems.push(format!(
                "{name} has {} locations on uninitialized branch: {words:?}",
                found.len()
            ));
        }
    }

    // Inline assembly `let x` shadows outer constant `x = 7`: whenever paused
    // before an opcode of `out := add(x, 1)`, outer `x` must neither be listed
    // nor located, and must be 7 at return.
    let ys_x = local(&evaluation, "x", yul_shadow);
    let ys_inner = span(text, "out := add(x, 1)");
    let ys_return = span(text, "return uint256(out) + uint256(x);");
    let ys_inner_steps = run
        .steps
        .iter()
        .filter(|step| {
            within(
                run.instructions.get(&step.pc).and_then(|inst| inst.code),
                ys_inner,
            )
        })
        .count();
    assert!(
        ys_inner_steps > 0,
        "yul_shadow must execute opcodes inside `out := add(x, 1)`"
    );
    let ys_listed_inner = evaluation.listed.get(&ys_x).map_or(0, |steps| {
        steps
            .iter()
            .filter(|&&step| {
                within(
                    run.instructions
                        .get(&run.steps[step].pc)
                        .and_then(|inst| inst.code),
                    ys_inner,
                )
            })
            .count()
    });
    if ys_listed_inner > 0 {
        judge.problems.push(format!(
            "yul_shadow outer `x` is listed {ys_listed_inner} times when paused at `out := add(x, 1)`"
        ));
    }
    let ys_located_inner = evaluation
        .observations
        .iter()
        .filter(|obs| {
            obs.ident == ys_x
                && within(
                    run.instructions
                        .get(&run.steps[obs.step].pc)
                        .and_then(|inst| inst.code),
                    ys_inner,
                )
        })
        .count();
    if ys_located_inner > 0 {
        judge.problems.push(format!(
            "yul_shadow outer `x` is located {ys_located_inner} times when paused at `out := add(x, 1)`"
        ));
    }
    judge.expect(
        "`yul_shadow` `x` at return",
        context,
        &ys_x,
        ys_return,
        &set(&[7]),
        &set(&[7]),
    );

    // Variable declared after a lambda inside the same function: `after_lam`
    // must neither be listed nor located on opcodes of `pure_rec(v + kw)`.
    let ls_after = local(&evaluation, "after_lam", lambda_scope);
    let ls_body = span(text, "pure_rec(v + kw)");
    let ls_body_steps = run
        .steps
        .iter()
        .filter(|step| {
            within(
                run.instructions.get(&step.pc).and_then(|inst| inst.code),
                ls_body,
            )
        })
        .count();
    assert!(
        ls_body_steps > 0,
        "lambda_scope must execute opcodes inside `pure_rec(v + kw)`"
    );
    let ls_listed_body = evaluation.listed.get(&ls_after).map_or(0, |steps| {
        steps
            .iter()
            .filter(|&&step| {
                within(
                    run.instructions
                        .get(&run.steps[step - 1].pc)
                        .and_then(|inst| inst.code),
                    ls_body,
                )
            })
            .count()
    });
    if ls_listed_body > 0 {
        judge.problems.push(format!(
            "lambda_scope `after_lam` is listed {ls_listed_body} times inside lambda body"
        ));
    }
    let ls_located_body = observed(&run, &evaluation, &ls_after, ls_body);
    if !ls_located_body.is_empty() {
        judge.problems.push(format!(
            "lambda_scope `after_lam` is located {} times inside lambda body",
            ls_located_body.len()
        ));
    }

    // Inline boundary: at a step where the opcode about to execute (`step`) is
    // inside `inlined_helper` (or another file such as `std`), the context from
    // `step - 1` must not list or locate `inline_boundary`'s locals (`c`, `x`).
    let ib_c = local(&evaluation, "c", inline_boundary);
    let ib_x = local(&evaluation, "x", inline_boundary);
    let mut ib_inlined_entries = 0usize;
    let mut ib_leaked_list = 0usize;
    let mut ib_leaked_loc = 0usize;
    for step in 1..run.steps.len() {
        let Some(prev) = run.instructions.get(&run.steps[step - 1].pc) else {
            continue;
        };
        let Some(next) = run.instructions.get(&run.steps[step].pc) else {
            continue;
        };
        let prev_in_caller = within(prev.code, inline_boundary);
        let next_in_helper = within(next.code, inlined_helper);
        let next_in_other_file = next.source.is_some_and(|s| s != run.main);
        if prev_in_caller && (next_in_helper || next_in_other_file) {
            ib_inlined_entries += 1;
            for var in &prev.variables {
                if var.declaration == Some(ib_c.1) || var.declaration == Some(ib_x.1) {
                    ib_leaked_list += 1;
                    if var.location.is_some() {
                        ib_leaked_loc += 1;
                    }
                }
            }
        }
    }
    println!(
        "stack-values: inline_boundary straight-line entries to helper/other-file: {ib_inlined_entries}, leaked listings: {ib_leaked_list}, leaked locations: {ib_leaked_loc}"
    );
    assert!(
        ib_inlined_entries > 0,
        "inline_boundary must observe straight-line transitions into inlined code"
    );
    if ib_leaked_list > 0 {
        judge.problems.push(format!(
            "inline_boundary leaked {ib_leaked_list} caller local listings ({ib_leaked_loc} located) across straight-line inline boundary"
        ));
    }

    // Zero-instruction reassignments (`x = uint256(99);`, `x = y;`, `w := 25`).
    for snippet in ["x = uint256(99);", "x = y;", "w := 25"] {
        let s = span(text, snippet);
        assert!(
            !run.instructions.values().any(|inst| within(inst.code, s)),
            "zero_inst_reassign expects `{snippet}` to emit zero opcodes"
        );
    }
    let zr_x = local(&evaluation, "x", zero_inst_reassign);
    let zr_y = local(&evaluation, "y", zero_inst_reassign);
    let zr_w = local(&evaluation, "w", zero_inst_reassign);
    let zr_b = span(text, "let b: uint256 = a + x;");
    let zr_c = span(text, "let c: uint256 = b + x;");
    let zr_ret = span(text, "return d + uint256(w);");
    judge.expect("`zr_y`", context, &zr_y, everywhere, &set(&[7]), &set(&[7]));
    judge.expect(
        "`zr_x` everywhere",
        context,
        &zr_x,
        everywhere,
        &set(&[6, 99, 7]),
        &set(&[6, 99, 7]),
    );
    judge.expect(
        "`zr_x` at b",
        context,
        &zr_x,
        zr_b,
        &set(&[99, 7]),
        &set(&[99]),
    );
    judge.expect("`zr_x` at c", context, &zr_x, zr_c, &set(&[7]), &set(&[7]));
    judge.expect(
        "`zr_w` everywhere",
        context,
        &zr_w,
        everywhere,
        &set(&[7, 25]),
        &set(&[7, 25]),
    );
    judge.expect(
        "`zr_w` at return",
        context,
        &zr_w,
        zr_ret,
        &set(&[25]),
        &set(&[25]),
    );

    // Inline assembly `y := x` and `x := x` on uninitialized locals: neither
    // `x` nor `y` may get a location on the uninitialized path.
    let au_x = local(&evaluation, "x", asm_uninit);
    let au_y = local(&evaluation, "y", asm_uninit);
    for (name, id) in [("asm_uninit `x`", &au_x), ("asm_uninit `y`", &au_y)] {
        let found = observed(&run, &evaluation, id, everywhere);
        if !found.is_empty() {
            let words: Vec<U256> = found
                .iter()
                .map(|&at| evaluation.observations[at].word)
                .collect();
            judge.problems.push(format!(
                "{name} has {} locations on uninitialized assembly copy: {words:?}",
                found.len()
            ));
        }
    }

    // Solcore `for` and Yul `for` shadowing outer `i = 99` and `x = 7`: outer
    // locals must not be listed or located at the loop headers/conditions, and
    // must keep their values at return.
    let fs_outer_i = ident("i", "let i: word = kw + 94;", 4);
    let fs_outer_x = ident("x", "let x: word = kw + 2;", 4);
    let fs_sol_for = function_span(text, "for (let i: word = 0;");
    let fs_yul_for = span(
        text,
        "for { let x := 0 } lt(x, kw) { x := add(x, 1) } {\n            ysum := add(ysum, x)\n        }",
    );
    let fs_ret = span(text, "let out2: word = out + 1;");
    for (label, outer, loop_span) in [
        ("for_shadow outer `i`", &fs_outer_i, fs_sol_for),
        ("for_shadow outer `x`", &fs_outer_x, fs_yul_for),
    ] {
        let loop_steps = run
            .steps
            .iter()
            .filter(|step| {
                within(
                    run.instructions.get(&step.pc).and_then(|inst| inst.code),
                    loop_span,
                )
            })
            .count();
        assert!(loop_steps > 0, "{label} loop must execute opcodes");
        let leaked_list = evaluation.listed.get(outer).map_or(0, |steps| {
            steps
                .iter()
                .filter(|&&step| {
                    within(
                        run.instructions
                            .get(&run.steps[step - 1].pc)
                            .and_then(|inst| inst.code),
                        loop_span,
                    )
                })
                .count()
        });
        if leaked_list > 0 {
            judge.problems.push(format!(
                "{label} is listed {leaked_list} times inside shadowing for loop"
            ));
        }
        let leaked_loc = observed(&run, &evaluation, outer, loop_span);
        if !leaked_loc.is_empty() {
            judge.problems.push(format!(
                "{label} is located {} times inside shadowing for loop",
                leaked_loc.len()
            ));
        }
    }
    judge.expect(
        "`for_shadow` outer `i`",
        context,
        &fs_outer_i,
        everywhere,
        &set(&[99]),
        &set(&[99]),
    );
    judge.expect(
        "`for_shadow` outer `x`",
        context,
        &fs_outer_x,
        everywhere,
        &set(&[7]),
        &set(&[7]),
    );
    for (label, outer) in [
        ("for_shadow outer `i`", &fs_outer_i),
        ("for_shadow outer `x`", &fs_outer_x),
    ] {
        let listed_after = evaluation.listed.get(outer).map_or(0, |steps| {
            steps
                .iter()
                .filter(|&&step| {
                    within(
                        run.instructions
                            .get(&run.steps[step - 1].pc)
                            .and_then(|inst| inst.code),
                        fs_ret,
                    )
                })
                .count()
        });
        assert!(
            listed_after > 0,
            "{label} must be listed again after the shadowing for loop"
        );
    }

    let mut checked = check_assignments(&run, &evaluation, mix, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, keep, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, dup_copies, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, dead_tail, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, branch_heads, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, const_locals, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, narrow_and_signed, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, uninit_branch, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, yul_shadow, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, lambda_scope, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, inline_boundary, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, zero_inst_reassign, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, asm_uninit, &mut judge.problems);
    checked += check_assignments(&run, &evaluation, for_shadow, &mut judge.problems);
    report(
        "stack-values",
        &run,
        &evaluation,
        &judge,
        &[
            ("a", a, mix),
            ("b", b, mix),
            ("acc", acc, mix),
            ("i", i, mix),
            ("p", p, keep),
            ("x", x, keep),
            ("y", y, keep),
            ("u", u, dup_copies),
            ("v", v, dup_copies),
            ("first", first, dup_copies),
            ("second", second, dup_copies),
            ("k", k, dead_tail),
            ("stale", stale, dead_tail),
            ("live", live, dead_tail),
            ("extra", extra, dead_tail),
            ("bx", bx, branch_heads),
            ("by", by, branch_heads),
            ("out", out, branch_heads),
            ("diff", diff, branch_heads),
            ("bump", bump, branch_heads),
            ("fixed", fixed, const_locals),
            ("flag", flag, const_locals),
            ("uninit", uninit, const_locals),
            ("asm_var", asm_var, const_locals),
            ("cond_var", cond_var, const_locals),
        ],
    );
    println!("stack-values: {checked} pairs of observations compared");
    assert!(checked > 0);
    finish(&judge);
}

/// A contract of a fixture, the calls that run it, and the functions of it that
/// run once in each call.
struct Entry {
    fixture: &'static str,
    contract: &'static str,
    /// Signature and arguments of each call; an empty signature is a call with no
    /// data, for a contract that does not dispatch.
    calls: &'static [(&'static str, &'static [u64])],
    /// The functions (a text that precedes them, and their header) whose
    /// variables property 2 is checked for. Each runs at most once per call.
    once: &'static [(Option<&'static str>, &'static str)],
    /// The fewest stack pointers that the calls must evaluate, so that a fixture
    /// whose locals all lost their pointers fails.
    pointers: usize,
}

const MAIN: &[(&str, &[u64])] = &[("main()", &[])];

const ENTRIES: &[Entry] = &[
    Entry {
        fixture: "storage-fields",
        contract: "StorageFields",
        calls: MAIN,
        once: &[(None, "function main(")],
        pointers: 1,
    },
    Entry {
        fixture: "stack-values",
        contract: "StackValues",
        calls: MAIN,
        once: &[
            (None, "function mix("),
            (None, "function keep("),
            (None, "function dup_copies("),
            (None, "function dead_tail("),
            (None, "function branch_heads("),
            (None, "function const_locals("),
            (None, "function narrow_and_signed("),
            (None, "function uninit_branch("),
            (None, "function yul_shadow("),
            (None, "function lambda_scope("),
            (None, "function inline_boundary("),
            (None, "function zero_inst_reassign("),
        ],
        pointers: 1,
    },
    Entry {
        fixture: "scopes",
        contract: "Scopes",
        calls: &[
            ("loop_sum()", &[]),
            ("block_sum(uint256)", &[1]),
            ("captured()", &[]),
        ],
        once: &[
            (None, "function loop_sum("),
            (None, "function block_sum("),
            (None, "function captured("),
        ],
        pointers: 1,
    },
    Entry {
        fixture: "scopes",
        contract: "Hiding",
        calls: MAIN,
        once: &[(Some("contract Hiding"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "calls",
        contract: "Calls",
        calls: &[
            ("chain(uint256)", &[3]),
            ("looped(uint256)", &[5]),
            ("operator(uint256,uint256)", &[7, 8]),
            ("recurse(uint256)", &[4]),
        ],
        once: &[],
        pointers: 0,
    },
    Entry {
        fixture: "no-std",
        contract: "AfterUnit",
        calls: &[("", &[])],
        once: &[(Some("contract AfterUnit"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "no-std",
        contract: "Tagged",
        calls: &[("", &[])],
        once: &[(Some("contract Tagged"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-slots",
        contract: "Slots",
        calls: MAIN,
        once: &[(Some("contract Slots"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-slots",
        contract: "AfterBool",
        calls: MAIN,
        once: &[(Some("contract AfterBool"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "types",
        contract: "Types",
        calls: MAIN,
        once: &[(Some("contract Types"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "types",
        contract: "Early",
        calls: MAIN,
        once: &[(Some("contract Early"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "types",
        contract: "AfterBool",
        calls: MAIN,
        once: &[(Some("contract AfterBool"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "types",
        contract: "AfterUnit",
        calls: MAIN,
        once: &[(Some("contract AfterUnit"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "types",
        contract: "Wide",
        calls: MAIN,
        once: &[(Some("contract Wide"), "function main(")],
        pointers: 0,
    },
    // Contracts that hold an enumeration of two, three or five constructors, and
    // the locals of those types: none has a stack location.
    Entry {
        fixture: "case-types",
        contract: "Lights",
        calls: &[
            ("setHead()", &[]),
            ("setTail()", &[]),
            ("setRed()", &[]),
            ("setGreen()", &[]),
        ],
        once: &[],
        pointers: 0,
    },
    Entry {
        fixture: "case-types",
        contract: "Dirs",
        calls: &[("setNorth()", &[]), ("setEast()", &[]), ("setSouth()", &[])],
        once: &[],
        pointers: 0,
    },
    Entry {
        fixture: "case-types",
        contract: "Days",
        calls: &[("setMon()", &[]), ("setFri()", &[])],
        once: &[],
        pointers: 0,
    },
    Entry {
        fixture: "case-types",
        contract: "Locals",
        calls: MAIN,
        once: &[(Some("contract Locals"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "no-std",
        contract: "WithBool",
        calls: &[("", &[])],
        once: &[(Some("contract WithBool"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-layout",
        contract: "AfterNarrow",
        calls: MAIN,
        once: &[(Some("contract AfterNarrow"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-layout",
        contract: "AfterUnit",
        calls: MAIN,
        once: &[(Some("contract AfterUnit"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-layout",
        contract: "AfterCompounds",
        calls: MAIN,
        once: &[(Some("contract AfterCompounds"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-layout",
        contract: "NeverAccessed",
        calls: MAIN,
        once: &[(Some("contract NeverAccessed"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-layout",
        contract: "Accessed",
        calls: MAIN,
        once: &[(Some("contract Accessed"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-custom",
        contract: "CustomSize",
        calls: MAIN,
        once: &[(Some("contract CustomSize"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-custom",
        contract: "NotConstant",
        calls: MAIN,
        once: &[(Some("contract NotConstant"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-custom",
        contract: "Loops",
        calls: MAIN,
        once: &[(Some("contract Loops"), "function main(")],
        pointers: 0,
    },
    Entry {
        fixture: "storage-custom",
        contract: "Beyond",
        calls: MAIN,
        once: &[(Some("contract Beyond"), "function main(")],
        pointers: 0,
    },
    // The setters of narrow and signed fields: no function of them runs once per
    // call to check, and the stack locations of their parameters are evaluated.
    Entry {
        fixture: "storage-layout",
        contract: "Narrow",
        calls: &[
            ("setU8(uint8)", &[7]),
            ("setFlag(bool)", &[1]),
            ("setI8(int8)", &[3]),
            ("setU128(uint128)", &[9]),
        ],
        once: &[],
        pointers: 0,
    },
];

/// Properties 1 and 2 on every contract of every fixture that has an entry
/// point: each advertised stack slot exists on the stack of the running code, and
/// a variable's advertised word changes only at an assignment to it.
#[test]
fn every_fixture_with_an_entry_point_has_stack_locations_that_match_the_running_code() {
    let fixtures: BTreeSet<String> = ethdebug_output::fixtures()
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    let covered: BTreeSet<String> = ENTRIES
        .iter()
        .map(|entry| entry.fixture.to_owned())
        .collect();
    assert_eq!(fixtures, covered, "every fixture needs an entry");

    // Each fixture is compiled once, whichever test asks first; the programs are
    // compiled side by side, and the runs that follow need none of them again.
    ethdebug_output::for_each_in_parallel(
        ENTRIES
            .iter()
            .map(|entry| entry.fixture)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        |fixture| {
            compile_fixture(fixture, false);
        },
    );
    let mut compiled: HashMap<&str, (String, Arc<Output>)> = HashMap::new();
    let (mut total_steps, mut total_pointers, mut total_observations, mut total_checked) =
        (0, 0, 0, 0);
    for entry in ENTRIES {
        let (text, output) = compiled
            .entry(entry.fixture)
            .or_insert_with(|| compile_fixture(entry.fixture, false));
        let label = format!("{} {}", entry.fixture, entry.contract);
        let (mut steps, mut pointers, mut observations, mut checked) = (0, 0, 0, 0);
        let mut problems = Vec::new();
        for run in run_calls_from(text, output, entry.contract, entry.calls, false) {
            let evaluation = evaluate(&run);
            problems.extend(evaluation.problems.iter().cloned());
            for (marker, header) in entry.once {
                let base = marker.map_or(0, |marker| run.text.find(marker).unwrap());
                let (start, end) = function_span(&run.text[base..], header);
                let function = (start + base as u64, end + base as u64);
                checked += check_assignments(&run, &evaluation, function, &mut problems);
            }
            steps += run.steps.len();
            pointers += evaluation.pointers;
            observations += evaluation.observations.len();
        }
        total_steps += steps;
        total_pointers += pointers;
        total_observations += observations;
        total_checked += checked;
        println!(
            "{label}: {steps} executed steps, {pointers} pointers evaluated, {observations} of them of locals of the fixture, {checked} pairs of observations compared, {} problems",
            problems.len()
        );
        assert!(
            pointers >= entry.pointers,
            "{label}: {pointers} pointers evaluated"
        );
        assert!(problems.is_empty(), "{label}: {}", problems.join("\n"));
    }
    println!(
        "every_fixture total: {total_steps} executed steps, {total_pointers} pointers evaluated, {total_observations} of them of locals of the fixture, {total_checked} pairs of observations compared, 0 problems"
    );
}

/// The environment variable that makes the driver write the file of the
/// pointers it did not write and why.
const EXPLAIN_MISSING: (&str, &str) = ("SOLCORE_ETHDEBUG_EXPLAIN_MISSING", "1");

/// The records of `ethdebug_missing_pointers.json` that belong to the runtime
/// program of `contract`.
fn read_missing(
    document: &serde_json::Value,
    contract: &str,
    main_id: &serde_json::Value,
) -> Missing {
    let reasons = document["reasons"].as_array().unwrap();
    let bindings = document["bindings"].as_array().unwrap();
    let mut missing = Missing::new();
    for row in document["rows"].as_array().unwrap() {
        if row[0] != contract {
            continue;
        }
        let pc = row[1].as_u64().unwrap() as usize;
        let at = row[2].as_i64().unwrap();
        let binding = (at >= 0).then(|| {
            let binding = &bindings[at as usize];
            let declaration = &binding["declaration"];
            MissingBinding {
                name: binding["identifier"].as_str().unwrap().to_owned(),
                declaration: (declaration[0].as_u64() == Some(source_number(main_id)))
                    .then(|| declaration[1].as_u64().unwrap()),
            }
        });
        let reason = reasons[row[3].as_u64().unwrap() as usize]
            .as_str()
            .unwrap()
            .to_owned();
        missing.entry(pc).or_default().push((binding, reason));
    }
    missing
}

/// The text with comments and string literal contents blanked, so that
/// brackets and keywords inside them do not count.
fn blanked(text: &str) -> Vec<u8> {
    let mut out = text.as_bytes().to_vec();
    let mut at = 0;
    while at < out.len() {
        if out[at] == b'/' && out.get(at + 1) == Some(&b'/') {
            while at < out.len() && out[at] != b'\n' {
                out[at] = b' ';
                at += 1;
            }
        } else if out[at] == b'/' && out.get(at + 1) == Some(&b'*') {
            out[at] = b' ';
            out[at + 1] = b' ';
            at += 2;
            while at < out.len() {
                if out[at] == b'*' && out.get(at + 1) == Some(&b'/') {
                    out[at] = b' ';
                    out[at + 1] = b' ';
                    at += 2;
                    break;
                }
                if out[at] != b'\n' {
                    out[at] = b' ';
                }
                at += 1;
            }
        } else if out[at] == b'"' {
            at += 1;
            while at < out.len() {
                let byte = out[at];
                if byte == b'\\' && at + 1 < out.len() {
                    out[at] = b' ';
                    out[at + 1] = b' ';
                    at += 2;
                    continue;
                }
                if byte == b'"' {
                    at += 1;
                    break;
                }
                if byte != b'\n' {
                    out[at] = b' ';
                }
                at += 1;
            }
        } else {
            at += 1;
        }
    }
    out
}

/// The index of the bracket that closes the one at `open`.
fn closing(text: &[u8], open: usize) -> usize {
    let (up, down) = match text[open] {
        b'(' => (b'(', b')'),
        b'{' => (b'{', b'}'),
        other => panic!("`{}` is not an opening bracket", other as char),
    };
    let mut depth = 0;
    for (at, &byte) in text.iter().enumerate().skip(open) {
        if byte == up {
            depth += 1;
        } else if byte == down {
            depth -= 1;
            if depth == 0 {
                return at;
            }
        }
    }
    panic!("the bracket at {open} is not closed");
}

/// The innermost opening parenthesis or brace that is not closed before `at`.
fn enclosing(text: &[u8], at: usize) -> usize {
    let (mut parentheses, mut braces) = (0, 0);
    for index in (0..at).rev() {
        match text[index] {
            b')' => parentheses += 1,
            b'(' if parentheses == 0 => return index,
            b'(' => parentheses -= 1,
            b'}' => braces += 1,
            b'{' if braces == 0 => return index,
            b'{' => braces -= 1,
            _ => {}
        }
    }
    panic!("nothing encloses {at}");
}

/// Where in the text a local is in scope by name resolution.
struct Scope {
    /// The range from the end of its declaring statement to the end of the
    /// block, or of the `for` statement for a variable of its header.
    range: (u64, u64),
    /// For a variable of a `for` header, the whole statement: the code of the
    /// loop itself (its test, its jumps) is stamped with that range.
    statement: Option<(u64, u64)>,
    /// Ranges inside `range` where a later declaration of the same name hides
    /// the local.
    holes: Vec<(u64, u64)>,
}

impl Scope {
    fn contains(&self, code: (u64, u64)) -> bool {
        let inside = |(start, end): (u64, u64)| start <= code.0 && code.0 + code.1 <= end;
        (inside(self.range) || self.statement == Some((code.0, code.0 + code.1)))
            && !self.holes.iter().any(|&hole| inside(hole))
    }
}

/// The scope by name resolution of the local called `name`, whose identifier is
/// declared at `declaration`: for a `let`, from the end of its statement to the
/// end of the enclosing block (the `for` statement for a variable of its header),
/// and for a parameter, a lambda's parameter or a variable of a `case` pattern
/// from its parenthesis to the end of the body that follows. A `let` of the same
/// name in it hides the local from its statement to the end of its block.
fn scope_of(text: &str, name: &str, declaration: u64) -> Scope {
    let bytes = blanked(text);
    let scope = scope_without_holes(text, &bytes, name, declaration);
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut holes = Vec::new();
    for (at, _) in text.match_indices(name) {
        let (before, after) = (&text[..at], bytes.get(at + name.len()).copied());
        if at as u64 == declaration
            || !(scope.range.0..scope.range.1).contains(&(at as u64))
            || before.bytes().next_back().is_some_and(is_word)
            || after.is_some_and(is_word)
            || !before.trim_end().ends_with("let")
            || bytes[at] == b' '
        {
            continue;
        }
        let hidden = scope_without_holes(text, &bytes, name, at as u64);
        holes.push(hidden.range);
    }
    Scope { holes, ..scope }
}

fn scope_without_holes(text: &str, bytes: &[u8], name: &str, declaration: u64) -> Scope {
    let declaration = declaration as usize;
    assert_eq!(&text[declaration..declaration + name.len()], name);
    let open = enclosing(bytes, declaration);
    let after_statement = || {
        let is_yul_let = text[declaration + name.len()..]
            .trim_start()
            .starts_with(":=");
        let mut depth = 0i32;
        for (at, &byte) in bytes.iter().enumerate().skip(declaration) {
            match byte {
                b'(' | b'{' | b'[' => depth += 1,
                b')' | b'}' | b']' if depth > 0 => depth -= 1,
                b';' if depth == 0 && !is_yul_let => return at + 1,
                b'\n' | b'}' if depth == 0 && is_yul_let => return at,
                _ => {}
            }
        }
        panic!("the declaration of `{name}` has no end");
    };
    let is_let = text[..declaration].trim_end().ends_with("let");
    if bytes[open] == b'{' {
        Scope {
            range: (after_statement() as u64, closing(bytes, open) as u64 + 1),
            statement: None,
            holes: Vec::new(),
        }
    } else {
        let close = closing(bytes, open);
        let body = close
            + bytes[close..]
                .iter()
                .position(|&byte| byte == b'{')
                .unwrap();
        let end = closing(bytes, body) as u64 + 1;
        if is_let {
            // The header of a `for`: the statement starts at its keyword.
            let keyword = text[..open].trim_end().len() - "for".len();
            assert!(text[keyword..].starts_with("for"), "a `let` in a header");
            Scope {
                range: (after_statement() as u64, end),
                statement: Some((keyword as u64, end)),
                holes: Vec::new(),
            }
        } else {
            Scope {
                range: (open as u64, end),
                statement: None,
                holes: Vec::new(),
            }
        }
    }
}

/// How the steps in the scope of one local fared.
#[derive(Default)]
struct Row {
    in_scope: usize,
    located: usize,
    /// Steps at which the local has a location outside the scope that the text
    /// gives it, which would mean the scope was misjudged.
    outside: usize,
    missing: BTreeMap<String, usize>,
}

/// What the measurement of one or more runs found.
#[derive(Default)]
struct Measured {
    locals: BTreeMap<Ident, Row>,
    /// The locals of other files (std): steps at which one has a location, and
    /// steps at which one is listed without, by reason.
    other_located: usize,
    other_missing: BTreeMap<String, usize>,
}

/// Whether the step about to run belongs to the code of the range `scope` of the
/// fixture's file: its opcode was made from a range inside it, or it was made
/// from none and the nearest opcodes with a range, before and after, are inside.
fn in_scope(run: &Run, scope: &Scope, step: usize) -> bool {
    let inside = |step: usize| -> Option<bool> {
        let instruction = run.instructions.get(&run.steps[step].pc)?;
        match (instruction.source, instruction.code) {
            (Some(source), Some(code)) if source == run.main => Some(scope.contains(code)),
            (Some(_), _) => Some(false),
            (None, _) => None,
        }
    };
    if let Some(known) = inside(step) {
        return known;
    }
    if run
        .instructions
        .get(&run.steps[step].pc)
        .is_none_or(|instruction| instruction.generated)
    {
        return false;
    }
    let before = (0..step).rev().find_map(inside);
    let after = (step + 1..run.steps.len()).find_map(inside);
    before == Some(true) && after == Some(true)
}

/// Whether the step about to run belongs to a source file other than the
/// fixture's own file (for example std), using the same unmapped-neighbour rule
/// as `in_scope`.
fn in_other_file(run: &Run, step: usize) -> bool {
    let other = |step: usize| -> Option<bool> {
        let instruction = run.instructions.get(&run.steps[step].pc)?;
        instruction.source.map(|source| source != run.main)
    };
    if let Some(known) = other(step) {
        return known;
    }
    if run
        .instructions
        .get(&run.steps[step].pc)
        .is_none_or(|instruction| instruction.generated)
    {
        return false;
    }
    let before = (0..step).rev().find_map(other);
    let after = (step + 1..run.steps.len()).find_map(other);
    before == Some(true) && after == Some(true)
}

/// Measures every local of the fixture's file that the run lists or that the
/// compiler reports, and sums the locals of other files.
fn measure(run: &Run, evaluation: &Evaluation, into: &mut Measured) {
    let mut idents: BTreeSet<Ident> = evaluation.listed.keys().cloned().collect();
    for entries in run.missing.values() {
        for (binding, _) in entries {
            if let Some(MissingBinding {
                name,
                declaration: Some(declaration),
            }) = binding
            {
                idents.insert((name.clone(), *declaration));
            }
        }
    }
    let located: BTreeSet<(Ident, usize)> = evaluation
        .observations
        .iter()
        .map(|observation| (observation.ident.clone(), observation.step))
        .collect();
    for ident in idents {
        let scope = scope_of(&run.text, &ident.0, ident.1);
        let row = into.locals.entry(ident.clone()).or_default();
        for step in 1..run.steps.len() {
            let here = in_scope(run, &scope, step);
            let has = located.contains(&(ident.clone(), step));
            if has && !here {
                row.outside += 1;
            }
            if !here {
                continue;
            }
            row.in_scope += 1;
            if has {
                row.located += 1;
                continue;
            }
            let entries = run
                .missing
                .get(&run.steps[step - 1].pc)
                .map_or(&[][..], Vec::as_slice);
            let reason = entries
                .iter()
                .find_map(|(binding, reason)| {
                    binding
                        .as_ref()
                        .is_some_and(|binding| {
                            binding.name == ident.0 && binding.declaration == Some(ident.1)
                        })
                        .then(|| reason.clone())
                })
                .or_else(|| {
                    entries.iter().find_map(|(binding, reason)| {
                        binding
                            .is_none()
                            .then(|| format!("no list at all: {reason}"))
                    })
                })
                .unwrap_or_else(|| "other bindings are listed and not this one".to_owned());
            *row.missing.entry(reason).or_default() += 1;
        }
    }
    into.other_located += evaluation.pointers - evaluation.observations.len();
    for step in 1..run.steps.len() {
        for (binding, reason) in run
            .missing
            .get(&run.steps[step - 1].pc)
            .map_or(&[][..], Vec::as_slice)
        {
            match binding {
                Some(binding) if binding.declaration.is_none() => {
                    *into.other_missing.entry(reason.clone()).or_default() += 1;
                }
                None if in_other_file(run, step) => {
                    *into
                        .other_missing
                        .entry(format!("no list at all: {reason}"))
                        .or_default() += 1;
                }
                _ => {}
            }
        }
    }
}

fn percent(part: usize, whole: usize) -> f64 {
    100.0 * part as f64 / whole.max(1) as f64
}

fn print_row(label: &str, row: &Row) {
    println!(
        "{label}: {} steps in scope, {} with a location ({:.1}%), {} located outside the text scope",
        row.in_scope,
        row.located,
        percent(row.located, row.in_scope),
        row.outside
    );
    let mut reasons: Vec<_> = row.missing.iter().collect();
    reasons.sort_by_key(|(_, count)| std::cmp::Reverse(**count));
    for (reason, count) in reasons {
        println!("    {count:6}  {reason}");
    }
}

/// The table of how many steps inside the scope of each local of the fixtures
/// have a stack location, and for the others why not. Run with
/// `--ignored --nocapture`; it asserts `total.outside == 0`, while the other
/// tests judge the locations that exist.
#[test]
#[ignore = "prints a table of measurements"]
fn how_many_steps_of_each_local_have_a_location() {
    let mut total = Row::default();
    let mut other = (0usize, BTreeMap::<String, usize>::new());
    let mut compiled: HashMap<&str, (String, Arc<Output>)> = HashMap::new();
    for entry in ENTRIES {
        let (text, output) = compiled
            .entry(entry.fixture)
            .or_insert_with(|| compile_fixture(entry.fixture, true));
        let mut measured = Measured::default();
        let mut steps = 0;
        for run in run_calls_from(text, output, entry.contract, entry.calls, true) {
            let evaluation = evaluate(&run);
            measure(&run, &evaluation, &mut measured);
            steps += run.steps.len();
        }
        println!(
            "== {} {}: {steps} executed steps",
            entry.fixture, entry.contract
        );
        let mut sum = Row::default();
        for ((name, at), row) in &measured.locals {
            if row.in_scope == 0 && row.outside == 0 {
                continue;
            }
            print_row(&format!("  `{name}`@{at}"), row);
            sum.in_scope += row.in_scope;
            sum.located += row.located;
            sum.outside += row.outside;
            for (reason, count) in &row.missing {
                *sum.missing.entry(reason.clone()).or_default() += count;
            }
        }
        print_row(
            &format!("{} {} locals of the fixture", entry.fixture, entry.contract),
            &sum,
        );
        total.in_scope += sum.in_scope;
        total.located += sum.located;
        total.outside += sum.outside;
        for (reason, count) in sum.missing {
            *total.missing.entry(reason).or_default() += count;
        }
        other.0 += measured.other_located;
        for (reason, count) in measured.other_missing {
            *other.1.entry(reason).or_default() += count;
        }
    }
    println!(
        "== all fixtures (one reason recorded per missing step, by priority: type not one word > no value label / untagged code > unverified or split stack > not on stack / value collision)"
    );
    print_row("locals of the fixtures", &total);
    let missing: usize = other.1.values().sum();
    println!(
        "locals of std (and other files): {} located, {missing} missing (listed binding-steps without a location + std steps with no list at all) ({:.1}% located)",
        other.0,
        percent(other.0, other.0 + missing)
    );
    let mut reasons: Vec<_> = other.1.iter().collect();
    reasons.sort_by_key(|(_, count)| std::cmp::Reverse(**count));
    for (reason, count) in reasons {
        println!("    {count:6}  {reason}");
    }
    assert_eq!(
        total.outside, 0,
        "no fixture local may be located outside its text scope"
    );
}
