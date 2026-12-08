//! Helpers shared by the tests that compile a program with `--ethdebug` and read
//! the files back: running the driver, reading the JSON documents and the hex
//! bytecode, walking a document for type identifiers and source ranges, and an
//! independent decoder of EVM bytecode.
//!
//! The decoder is deliberately not the compiler's: a test that compared the
//! emitted offsets with the compiler's own disassembler would agree with it
//! whenever both were wrong in the same way.

#![allow(dead_code)]

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::{Arc, Mutex, OnceLock},
    time::{SystemTime, UNIX_EPOCH},
};

use serde_json::Value;

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn std_root() -> PathBuf {
    repo_root().join("std")
}

static TEMP_COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub fn temp_dir(label: &str) -> PathBuf {
    let count = TEMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "solcore-driver-ethdebug-{label}-{}-{count}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time after epoch")
            .as_nanos()
    ))
}

/// Writes `files` (name and contents) into a new directory and returns it. The
/// caller removes the directory.
pub fn write_program(label: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = temp_dir(label);
    fs::create_dir_all(&dir).expect("create temp dir");
    for (name, contents) in files {
        fs::write(dir.join(name), contents).expect("write source");
    }
    dir
}

/// Calls `work` on each of `items`, on up to eight threads, and returns when all
/// are done. Each item starts a driver process, so a test that compiles many
/// programs takes the time of the longest ones, not of their sum, on a machine
/// with several cores. A panic in `work` is reported by that thread; the call
/// panics after the other items are done.
pub fn for_each_in_parallel<T: Send>(items: Vec<T>, work: impl Fn(T) + Sync) {
    let queue = std::sync::Mutex::new(items.into_iter());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let next = queue.lock().unwrap().next();
                    let Some(item) = next else { break };
                    work(item);
                }
            });
        }
    });
}

/// A contract with one function, the program of the first ethdebug CLI test.
pub const SINGLE: &str = r#"
pragma solcore;
import * from std;
import * from std.dispatch;

contract C {
    function twice(x: uint256) public returns (uint256) {
        return x + x;
    }
}
"#;

/// A program of two files: `main.sol` calls a function of `ops.sol`, which is
/// written with CRLF line ends and a multi-byte character before the target, so
/// that byte offsets and character offsets differ.
pub const CROSS_MAIN: &str = "pragma solcore;
import * from std;
import * from std.dispatch;
import { bump } from ops;
contract CrossFile {
    seeded: word;
    constructor(x: uint256) { seeded = bump(toWord(x)); }
    function run(x: uint256) public returns (uint256) { return uint256(bump(toWord(x))); }
}
";
pub const CROSS_OPS: &str = concat!(
    "pragma solcore;\r\n",
    "// π before the target distinguishes bytes from characters.\r\n",
    "function bump(x: word) returns (word) {\r\n",
    "    let y: word;\r\n",
    "    assembly { y := add(x, 13) }\r\n",
    "    return y;\r\n",
    "}\r\n",
    "export { bump };\r\n",
);

/// A program with no contract: the compiler wraps `main` in a contract of its
/// own, `OutputDeploy`.
pub const STANDALONE_ENTRY: &str = "function main() returns (word) { return 7; }";
pub const STANDALONE: &str = "pragma solcore;\n// Entry for the generated object.\nfunction main() returns (word) { return 7; }\n";

/// The directories of `tests/ethdebug`, each a program of its own, by name.
pub fn fixtures() -> Vec<(String, PathBuf)> {
    // The directory does not exist before the first fixture is added.
    let Ok(entries) = fs::read_dir(repo_root().join("tests/ethdebug")) else {
        return Vec::new();
    };
    let mut found: Vec<(String, PathBuf)> = entries
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("main.sol").is_file())
        .map(|path| {
            (
                path.file_name().unwrap().to_string_lossy().into_owned(),
                path,
            )
        })
        .collect();
    found.sort();
    found
}

/// A program that the ethdebug tests compile: a directory of `tests/ethdebug` or an
/// inline program of the CLI tests, written to a directory of its own.
pub struct Case {
    pub name: String,
    pub dir: PathBuf,
    /// Whether the directory was written for this test and is removed after it.
    pub temporary: bool,
}

pub fn cases() -> Vec<Case> {
    let mut cases: Vec<Case> = fixtures()
        .into_iter()
        .map(|(name, dir)| Case {
            name: format!("tests/ethdebug/{name}"),
            dir,
            temporary: false,
        })
        .collect();
    let inline: [(&str, &[(&str, &str)]); 3] = [
        ("single", &[("main.sol", SINGLE)]),
        (
            "cross-file",
            &[("main.sol", CROSS_MAIN), ("ops.sol", CROSS_OPS)],
        ),
        ("standalone entry", &[("main.sol", STANDALONE)]),
    ];
    for (name, files) in inline {
        cases.push(Case {
            name: format!("inline {name}"),
            dir: write_program("conformance", files),
            temporary: true,
        });
    }
    cases
}

impl Drop for Case {
    fn drop(&mut self) {
        if self.temporary {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }
}

/// Runs the driver in `source_dir` on `main.sol` with `flags`, writing to a new
/// output directory. Panics with the driver's stderr when it fails.
///
/// The result is shared: a program that is compiled with the same flags again,
/// in this test or another test of the same binary, is not compiled again.
/// [`compile_fresh`] is for a test that compiles on purpose more than once.
pub fn compile(source_dir: &Path, flags: &[&str]) -> Arc<Output> {
    try_compile(source_dir, flags).unwrap_or_else(|stderr| {
        panic!(
            "driver failed on {}\nstderr:\n{stderr}",
            source_dir.display()
        )
    })
}

/// Like [`compile`], with the driver's stderr as the error when it fails.
pub fn try_compile(source_dir: &Path, flags: &[&str]) -> Result<Arc<Output>, String> {
    try_compile_shared(source_dir, flags, &[])
}

/// Like [`compile`], with the environment variables `env` set for the driver.
pub fn compile_with_env(source_dir: &Path, flags: &[&str], env: &[(&str, &str)]) -> Arc<Output> {
    try_compile_shared(source_dir, flags, env).unwrap_or_else(|stderr| {
        panic!(
            "driver failed on {}\nstderr:\n{stderr}",
            source_dir.display()
        )
    })
}

/// Like [`compile`], and each call runs the driver. For the test of a property
/// of two runs, such as the same output from the same input.
pub fn compile_fresh(source_dir: &Path, flags: &[&str]) -> Output {
    try_compile_with_env(source_dir, flags, &std_root(), &[]).unwrap_or_else(|stderr| {
        panic!(
            "driver failed on {}\nstderr:\n{stderr}",
            source_dir.display()
        )
    })
}

type Compiled = Arc<OnceLock<Result<Arc<Output>, String>>>;

/// The compilations of this process, by what they depend on: the text of the
/// files of the source directory, the flags and the environment. A second
/// request for one waits for the first run and gets its result.
static SHARED: Mutex<BTreeMap<String, Compiled>> = Mutex::new(BTreeMap::new());

fn try_compile_shared(
    source_dir: &Path,
    flags: &[&str],
    env: &[(&str, &str)],
) -> Result<Arc<Output>, String> {
    let mut key = format!("{flags:?} {env:?}");
    let mut files: Vec<PathBuf> = fs::read_dir(source_dir)
        .unwrap_or_else(|error| panic!("{}: {error}", source_dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_file())
        .collect();
    files.sort();
    for file in files {
        key.push_str(&format!(
            "\n{}\n{}",
            file.file_name().unwrap().to_string_lossy(),
            fs::read_to_string(&file).unwrap_or_default()
        ));
    }
    let compiled = SHARED.lock().unwrap().entry(key).or_default().clone();
    compiled
        .get_or_init(|| try_compile_with_env(source_dir, flags, &std_root(), env).map(Arc::new))
        .clone()
}

/// Like [`try_compile`], with the standard library at `std_root`. Each call runs
/// the driver.
pub fn try_compile_with_std(
    source_dir: &Path,
    flags: &[&str],
    std_root: &Path,
) -> Result<Output, String> {
    try_compile_with_env(source_dir, flags, std_root, &[])
}

/// Like [`try_compile_with_std`], with the environment variables `env` set for
/// the driver.
pub fn try_compile_with_env(
    source_dir: &Path,
    flags: &[&str],
    std_root: &Path,
    env: &[(&str, &str)],
) -> Result<Output, String> {
    let dir = temp_dir("out");
    let result = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .current_dir(source_dir)
        .args(flags)
        .args(["--opt-level", "0", "-o"])
        .arg(&dir)
        .arg("--std-root")
        .arg(std_root)
        .arg("main.sol")
        .envs(env.iter().copied())
        .output()
        .expect("run driver");
    let output = Output::read(&dir);
    let _ = fs::remove_dir_all(&dir);
    if result.status.success() {
        Ok(output)
    } else {
        Err(String::from_utf8_lossy(&result.stderr).into_owned())
    }
}

/// The files the driver wrote, read when the driver was done, so that an output
/// can be shared by tests without a directory that stays behind.
pub struct Output {
    files: BTreeMap<String, Vec<u8>>,
}

impl Output {
    /// The files of the directory `dir`.
    pub fn read(dir: &Path) -> Output {
        let files = fs::read_dir(dir)
            .map(|entries| {
                entries
                    .map(|entry| entry.unwrap())
                    .filter(|entry| entry.path().is_file())
                    .map(|entry| {
                        (
                            entry.file_name().into_string().unwrap(),
                            fs::read(entry.path()).unwrap(),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        Output { files }
    }

    pub fn text(&self, name: &str) -> String {
        let bytes = self
            .files
            .get(name)
            .unwrap_or_else(|| panic!("{name}: the driver wrote no such file"));
        String::from_utf8(bytes.clone()).unwrap_or_else(|error| panic!("{name}: {error}"))
    }

    pub fn json(&self, name: &str) -> Value {
        serde_json::from_str(&self.text(name)).unwrap_or_else(|error| panic!("{name}: {error}"))
    }

    /// The bytes of a `.bin` or `.bin-runtime` file, which hold them as hex.
    pub fn bytes(&self, name: &str) -> Vec<u8> {
        let text = self.text(name);
        let hex = text.trim();
        assert!(
            hex.len().is_multiple_of(2) && hex.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "{name} is not hex"
        );
        (0..hex.len() / 2)
            .map(|at| u8::from_str_radix(&hex[2 * at..2 * at + 2], 16).unwrap())
            .collect()
    }

    /// The names of the files in the directory, sorted.
    pub fn files(&self) -> Vec<String> {
        self.files.keys().cloned().collect()
    }

    /// The contracts that have an ethdebug program, sorted.
    pub fn contracts(&self) -> Vec<String> {
        self.files()
            .iter()
            .filter_map(|name| name.strip_suffix("_ethdebug.json").map(str::to_owned))
            .collect()
    }

    pub fn compilation(&self) -> Value {
        self.json("ethdebug_compilation.json")
    }

    pub fn resources(&self) -> Value {
        self.json("ethdebug_resources.json")
    }

    /// The id that the compilation gives the source at `path`.
    pub fn source_id(&self, path: &str) -> Value {
        let compilation = self.compilation();
        let source = compilation["sources"]
            .as_array()
            .unwrap()
            .iter()
            .find(|source| source["path"] == path)
            .unwrap_or_else(|| panic!("`{path}` is not a source"));
        source["id"].clone()
    }

    /// The creation program and the runtime program of `contract`, with the
    /// bytes of the code each describes. The creation bytecode is the code of the
    /// creation program followed by the runtime code.
    pub fn programs(&self, contract: &str) -> [(Value, Vec<u8>); 2] {
        let creation = self.bytes(&format!("{contract}.bin"));
        let runtime = self.bytes(&format!("{contract}.bin-runtime"));
        // A program with no contract has one piece of code, which is both.
        let init = if creation == runtime {
            creation.clone()
        } else {
            creation
                .strip_suffix(runtime.as_slice())
                .expect("the creation bytecode embeds the runtime bytecode")
                .to_vec()
        };
        [
            (self.json(&format!("{contract}_ethdebug.json")), init),
            (
                self.json(&format!("{contract}_ethdebug-runtime.json")),
                runtime,
            ),
        ]
    }
}

/// The identifiers of the types that `value` names. A type is named by
/// `{"type": {"id": ...}}`; the compilation reference `{"id": ...}` of a program
/// is not one.
pub fn type_ids(value: &Value, found: &mut Vec<String>) {
    match value {
        Value::Object(object) => {
            if let Some(Value::Object(ty)) = object.get("type")
                && let (1, Some(id)) = (ty.len(), ty.get("id").and_then(Value::as_str))
            {
                found.push(id.to_owned());
            }
            object.values().for_each(|value| type_ids(value, found));
        }
        Value::Array(items) => items.iter().for_each(|value| type_ids(value, found)),
        _ => {}
    }
}

/// The number that a source id stands for. The ids are strings in the documents;
/// the compiler numbers its sources, so each is the decimal text of a number.
pub fn source_number(id: &Value) -> u64 {
    id.as_str()
        .expect("a string source id")
        .parse()
        .expect("a numeric source id")
}

/// A source range of a document: `{"source": {"id": n}, "range": {"offset": o,
/// "length": l}}`, which a code context, a declaration and the definition of a
/// contract all use.
pub struct SourceRange {
    pub source: u64,
    pub offset: u64,
    pub length: u64,
}

pub fn source_ranges(value: &Value, found: &mut Vec<SourceRange>) {
    match value {
        Value::Object(object) => {
            if let (Some(source), Some(range)) = (object.get("source"), object.get("range")) {
                found.push(SourceRange {
                    source: source_number(&source["id"]),
                    offset: range["offset"].as_u64().expect("a numeric offset"),
                    length: range["length"].as_u64().expect("a numeric length"),
                });
            }
            object
                .values()
                .for_each(|value| source_ranges(value, found));
        }
        Value::Array(items) => items.iter().for_each(|value| source_ranges(value, found)),
        _ => {}
    }
}

/// One instruction of EVM bytecode as the yellow paper decodes it.
pub struct Decoded {
    pub pc: usize,
    pub opcode: u8,
    /// The bytes after the opcode that belong to it; fewer than `immediate_len`
    /// when the code ends first.
    pub immediate: Vec<u8>,
}

impl Decoded {
    pub fn end(&self) -> usize {
        self.pc + 1 + self.immediate.len()
    }
}

/// The number of bytes that follow `opcode` and belong to it: PUSH1 to PUSH32
/// take 1 to 32, every other opcode takes none.
pub fn immediate_len(opcode: u8) -> usize {
    match opcode {
        0x60..=0x7f => usize::from(opcode - 0x5f),
        _ => 0,
    }
}

pub fn decode(code: &[u8]) -> Vec<Decoded> {
    let mut decoded = Vec::new();
    let mut pc = 0;
    while pc < code.len() {
        let opcode = code[pc];
        let end = (pc + 1 + immediate_len(opcode)).min(code.len());
        decoded.push(Decoded {
            pc,
            opcode,
            immediate: code[pc + 1..end].to_vec(),
        });
        pc = end;
    }
    decoded
}

/// The name of `opcode` in revm's table, which is not the compiler's. A byte
/// that is no opcode is `INVALID`, as the ethdebug draft writes it.
pub fn opcode_name(opcode: u8) -> String {
    revm::bytecode::opcode::OpCode::new(opcode)
        .map_or("INVALID", |op| op.as_str())
        .to_owned()
}

// Execution in revm.

use revm::{
    Context, InspectCommitEvm, Inspector, MainBuilder, MainContext,
    context::TxEnv,
    context_interface::result::{ExecutionResult, Output as TxOutput, SuccessReason},
    database::InMemoryDB,
    interpreter::{Interpreter, interpreter_types::Jumps},
    primitives::{Address, Bytes, TxKind, U256, address, hardfork::SpecId, keccak256},
    state::AccountInfo,
};

pub const CALLER: Address = address!("0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266");

/// The program counter and the stack before an executed opcode.
pub struct Step {
    pub pc: usize,
    /// Bottom first.
    pub stack: Vec<U256>,
}

/// Records the steps of the frame that runs `runtime`, once armed: the frame
/// whose bytecode is `runtime` exactly, or, for `deployment`, starts with it
/// (the creation code is followed by the constructor arguments). For a
/// deployment `runtime` holds the creation code.
struct Recorder {
    runtime: Vec<u8>,
    deployment: bool,
    armed: bool,
    bound: bool,
    steps: Vec<Step>,
}

impl<CTX> Inspector<CTX> for Recorder {
    fn initialize_interp(&mut self, interp: &mut Interpreter, _: &mut CTX) {
        if self.armed {
            self.armed = false;
            let bytecode = interp.bytecode.original_byte_slice();
            self.bound = if self.deployment {
                bytecode.starts_with(&self.runtime)
            } else {
                bytecode == self.runtime
            };
        }
    }

    fn step(&mut self, interp: &mut Interpreter, _: &mut CTX) {
        if self.bound {
            self.steps.push(Step {
                pc: interp.bytecode.pc(),
                stack: interp.stack.data().clone(),
            });
        }
    }
}

/// How a transaction ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Exit {
    Stop,
    Return,
    /// `REVERT`: the call failed and its changes were undone.
    Revert,
}

/// What deploying a contract and calling it saw.
pub struct Execution {
    /// The steps of the creation code that the deployment ran.
    pub creation: Vec<Step>,
    /// The steps of the runtime code of each call, in the order of the calls.
    pub calls: Vec<Vec<Step>>,
    /// How each call ended, in the order of the calls.
    pub exits: Vec<Exit>,
    /// The number of bytes of revert data of each call, 0 for a call that did not
    /// revert.
    pub revert_data: Vec<usize>,
    /// The words in the storage of the contract after each call, in the order of
    /// the calls.
    pub storage_after: Vec<BTreeMap<U256, U256>>,
    /// The words in the storage of the contract after the last call.
    pub storage: BTreeMap<U256, U256>,
}

/// The calldata of a call of `signature` with `words` as arguments.
pub fn call_data(signature: &str, words: &[U256]) -> Vec<u8> {
    let mut data = keccak256(signature.as_bytes())[..4].to_vec();
    for word in words {
        data.extend_from_slice(&word.to_be_bytes::<32>());
    }
    data
}

/// The words in the storage of `$contract` that the journal of `$ctx` holds.
macro_rules! storage_of {
    ($ctx:expr, $contract:expr) => {
        $ctx.journaled_state
            .database
            .cache
            .accounts
            .get(&$contract)
            .map(|account| {
                account
                    .storage
                    .iter()
                    .map(|(&slot, &word)| (slot, word))
                    .collect::<BTreeMap<U256, U256>>()
            })
            .unwrap_or_default()
    };
}

/// Deploys `init`, then sends each of `calls` to the contract in a transaction of
/// its own. The steps of the frame that runs the creation code and of the frame
/// that runs `runtime` in each call are recorded. Every transaction must succeed.
pub fn execute(init: &[u8], runtime: &[u8], calls: &[Vec<u8>]) -> Execution {
    let execution = execute_allowing_reverts(init, runtime, calls);
    assert!(
        execution.exits.iter().all(|exit| *exit != Exit::Revert),
        "a call reverted: {:?}",
        execution.exits
    );
    execution
}

/// As [`execute`], but a call may revert; [`Execution::exits`] says which ones
/// did. Deployment must succeed, and so must a call that does not revert.
pub fn execute_allowing_reverts(init: &[u8], runtime: &[u8], calls: &[Vec<u8>]) -> Execution {
    let mut db = InMemoryDB::default();
    db.insert_account_info(
        CALLER,
        AccountInfo::default().with_balance(U256::from(10u128.pow(20))),
    );
    let evm = Context::mainnet()
        .with_db(db)
        .modify_cfg_chained(|cfg| {
            cfg.set_spec_and_mainnet_gas_params(SpecId::OSAKA);
            cfg.memory_limit = 16 * 1024 * 1024;
        })
        .modify_block_chained(|block| {
            block.basefee = 0;
            block.gas_limit = 10_000_000;
            block.number = U256::from(1);
            block.timestamp = U256::from(1);
        })
        .build_mainnet();
    let tx = |kind, data: Bytes, nonce, gas| {
        TxEnv::builder()
            .caller(CALLER)
            .kind(kind)
            .data(data)
            .nonce(nonce)
            .gas_limit(gas)
            .gas_price(0)
            .build_fill()
    };
    let recorder = Recorder {
        runtime: init.to_vec(),
        deployment: true,
        armed: true,
        bound: false,
        steps: Vec::new(),
    };
    let mut inspected = evm.with_inspector(recorder);
    let deployed = inspected
        .inspect_tx_commit(tx(TxKind::Create, init.to_vec().into(), 0, 10_000_000))
        .expect("deployment runs");
    let ExecutionResult::Success {
        output: TxOutput::Create(_, Some(contract_address)),
        ..
    } = deployed
    else {
        panic!("deployment failed: {deployed:?}");
    };
    assert!(
        inspected.inspector.bound,
        "the recorded frame runs the creation code"
    );
    let creation = std::mem::take(&mut inspected.inspector.steps);
    inspected.inspector.runtime = runtime.to_vec();
    inspected.inspector.deployment = false;
    let mut recorded = Vec::new();
    let mut exits = Vec::new();
    let mut revert_data = Vec::new();
    let mut storage_after = Vec::new();
    for (at, data) in calls.iter().enumerate() {
        inspected.inspector.armed = true;
        inspected.inspector.bound = false;
        let called = inspected
            .inspect_tx_commit(tx(
                TxKind::Call(contract_address),
                data.clone().into(),
                at as u64 + 1,
                1_000_000,
            ))
            .expect("the call runs");
        revert_data.push(match &called {
            ExecutionResult::Revert { output, .. } => output.len(),
            _ => 0,
        });
        exits.push(match called {
            ExecutionResult::Success {
                reason: SuccessReason::Stop,
                ..
            } => Exit::Stop,
            ExecutionResult::Success {
                reason: SuccessReason::Return,
                ..
            } => Exit::Return,
            ExecutionResult::Revert { .. } => Exit::Revert,
            other => panic!("call {at} failed: {other:?}"),
        });
        assert!(
            inspected.inspector.bound,
            "the recorded frame runs the runtime code"
        );
        recorded.push(std::mem::take(&mut inspected.inspector.steps));
        storage_after.push(storage_of!(inspected.ctx, contract_address));
    }
    let storage = storage_of!(inspected.ctx, contract_address);
    Execution {
        creation,
        calls: recorded,
        exits,
        revert_data,
        storage_after,
        storage,
    }
}

/// A copy of the standard library in a new directory, with `edits` applied to
/// `std.sol`: each is a text that occurs once in it and the text to put there.
/// The caller removes the directory.
pub fn edited_std(label: &str, edits: &[(&str, &str)]) -> PathBuf {
    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("create std copy");
        for entry in fs::read_dir(from).expect("read std") {
            let entry = entry.expect("std entry");
            let target = to.join(entry.file_name());
            if entry.file_type().expect("std entry type").is_dir() {
                copy(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), target).expect("copy std file");
            }
        }
    }
    let dir = temp_dir(label);
    copy(&std_root(), &dir);
    let path = dir.join("std.sol");
    let text = fs::read_to_string(&path).expect("read std.sol");
    fs::write(&path, apply_edits(&text, edits)).expect("write std.sol");
    dir
}

/// `text` with `edits` applied, after its line ends are made `\n`: the edits are
/// written with `\n` line ends, and a checkout may have given the library `\r\n`
/// ones (Git for Windows, `core.autocrlf`). The compiler reads the result, so
/// no offset in the text is compared with another one.
pub fn apply_edits(text: &str, edits: &[(&str, &str)]) -> String {
    let mut text = text.replace("\r\n", "\n");
    for (old, new) in edits {
        assert_eq!(
            text.matches(old).count(),
            1,
            "`{old}` is not in std.sol once"
        );
        text = text.replacen(old, new, 1);
    }
    text
}

/// The type that a variable's `type` member stands for: the entry of the
/// resources' type table when it is `{"id": ...}`, and the member itself when the
/// type is written in place.
pub fn resolve_type<'a>(types: &'a Value, ty: &'a Value) -> &'a Value {
    match ty.get("id").and_then(Value::as_str) {
        Some(id) => &types[id],
        None => ty,
    }
}

/// How many variants a type is or contains, with the number of cases of the
/// widest one: `None` when it holds no variant. A type is followed through the
/// type table, so a data type that holds itself is visited once.
pub fn widest_variant(types: &Value, ty: &Value) -> Option<usize> {
    let mut seen = std::collections::BTreeSet::new();
    let mut pending = vec![ty];
    let mut widest = None;
    while let Some(value) = pending.pop() {
        match value {
            Value::Object(object) => {
                if let (1, Some(id)) = (object.len(), object.get("id").and_then(Value::as_str)) {
                    if seen.insert(id.to_owned()) {
                        pending.push(&types[id]);
                    }
                    continue;
                }
                if object.get("kind") == Some(&Value::from("variant")) {
                    let cases = object["cases"].as_array().map_or(0, Vec::len);
                    widest = widest.max(Some(cases));
                }
                pending.extend(object.values());
            }
            Value::Array(items) => pending.extend(items),
            _ => {}
        }
    }
    widest
}

/// The variables of the runtime programs of `output` whose type is, or contains,
/// a variant, counted by the cases of the widest variant they hold (at most two, or
/// three or more), and the names of those among them that have a pointer. The
/// pointer templates of the resources document locate the entries of a mapping
/// field (`solcore$<contract>$<field>$entry`); `with_template` names those whose
/// field has a type that holds a variant, and `templates` counts all that were
/// looked up.
#[derive(Default)]
pub struct VariantVariables {
    pub at_most_two: usize,
    pub three_or_more: usize,
    pub with_pointer: Vec<String>,
    pub templates: usize,
    pub with_template: Vec<String>,
}

pub fn variant_variables(output: &Output) -> VariantVariables {
    let resources = output.resources();
    let types = &resources["types"];
    let mut found = VariantVariables::default();
    for contract in output.contracts() {
        let [_, (runtime, _)] = output.programs(&contract);
        let mut lists: Vec<&Value> = vec![&runtime["context"]["variables"]];
        lists.extend(
            runtime["instructions"]
                .as_array()
                .unwrap()
                .iter()
                .map(|instruction| &instruction["context"]["variables"]),
        );
        for variable in lists.into_iter().filter_map(Value::as_array).flatten() {
            let Some(ty) = variable.get("type") else {
                continue;
            };
            match widest_variant(types, ty) {
                None => continue,
                Some(cases) if cases >= 3 => found.three_or_more += 1,
                Some(_) => found.at_most_two += 1,
            }
            if variable.get("pointer").is_some() {
                found
                    .with_pointer
                    .push(format!("{contract} {}", variable["identifier"]));
            }
        }
    }
    // A mapping field is located by a template that is named for its contract and
    // field, and not by a pointer on the variable. The template is for a key and
    // a value of one word, so the field's type must hold no variant.
    for name in resources["pointers"].as_object().unwrap().keys() {
        let Some((contract, field)) = name
            .strip_prefix("solcore$")
            .and_then(|rest| rest.strip_suffix("$entry"))
            .and_then(|rest| rest.split_once('$'))
        else {
            continue;
        };
        let [_, (runtime, _)] = output.programs(contract);
        let field = runtime["context"]["variables"]
            .as_array()
            .and_then(|variables| {
                variables
                    .iter()
                    .find(|variable| variable["identifier"] == field)
            })
            .unwrap_or_else(|| panic!("`{name}` names no field of the runtime program"));
        found.templates += 1;
        if field
            .get("type")
            .is_some_and(|ty| widest_variant(types, ty).is_some())
        {
            found.with_template.push(name.clone());
        }
    }
    found
}
