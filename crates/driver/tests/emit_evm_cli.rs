use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};

const OBJECT_LESS_MAIN: &str = "pragma solcore;\nfunction main() returns (word) { return 42; }\n";

const TWO_CONTRACTS: &str = r#"
pragma solcore;
contract A {
  function main() public returns (word) { return 1; }
}

contract B {
  function main() public returns (word) { return 2; }
}
"#;

fn run_driver(args: &[&dyn AsRef<std::ffi::OsStr>]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_solcore-driver"));
    for arg in args {
        command.arg(arg.as_ref());
    }
    command.output().expect("run driver")
}

fn stdout_of(output: &Output) -> String {
    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout.clone()).expect("UTF-8 output")
}

/// Returns the decoded bytes of one `0x`-prefixed hex line.
fn decode_hex_line(text: &str) -> Vec<u8> {
    let hex = text
        .strip_suffix('\n')
        .expect("output ends with a newline")
        .strip_prefix("0x")
        .expect("output starts with 0x");
    assert!(!hex.is_empty(), "empty bytecode");
    assert_eq!(hex.len() % 2, 0, "odd number of hex digits");
    assert!(
        hex.bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
        "not lowercase hex: {hex}"
    );
    (0..hex.len())
        .step_by(2)
        .map(|index| u8::from_str_radix(&hex[index..index + 2], 16).expect("hex digit pair"))
        .collect()
}

#[test]
fn emit_evm_writes_hex_to_stdout_and_to_a_file() {
    let dir = temp_dir("emit-evm-output");
    let input = dir.join("main.sol");
    let output_dir = dir.join("artifacts");
    fs::write(&input, OBJECT_LESS_MAIN).expect("write source");

    let stdout = stdout_of(&run_driver(&[&"--emit-evm", &input]));
    let bytes = decode_hex_line(&stdout);
    assert!(bytes.len() > 4, "implausibly short bytecode: {stdout}");

    let file_output = run_driver(&[&"--output-dir", &output_dir, &"--emit-evm=main.hex", &input]);
    assert!(stdout_of(&file_output).is_empty(), "unexpected stdout");
    let file = fs::read_to_string(output_dir.join("main.hex")).expect("read emitted file");
    assert_eq!(file, stdout);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emit_evm_accepts_a_contract() {
    let dir = temp_dir("emit-evm-contract");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\ncontract C {\n  function main() public returns (word) { return 42; }\n}\n",
    )
    .expect("write source");

    let bytes = decode_hex_line(&stdout_of(&run_driver(&[&"--emit-evm", &input])));
    assert!(bytes.len() > 4, "implausibly short bytecode");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emit_evm_requires_one_top_level_object_or_selection() {
    let dir = temp_dir("emit-evm-multi-object");
    let input = dir.join("main.sol");
    fs::write(&input, TWO_CONTRACTS).expect("write source");

    let multi = run_driver(&[&"--emit-evm", &input]);
    assert_eq!(multi.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&multi.stderr);
    assert!(
        stderr.contains("EVM output requires one top-level object"),
        "{stderr}"
    );
    assert!(stderr.contains("ADeploy, BDeploy"), "{stderr}");
    assert!(stderr.contains("--emit-evm-object"), "{stderr}");

    let a = stdout_of(&run_driver(&[
        &"--emit-evm",
        &"--emit-evm-object=ADeploy",
        &input,
    ]));
    let b = stdout_of(&run_driver(&[
        &"--emit-evm",
        &"--emit-evm-object",
        &"BDeploy",
        &input,
    ]));
    assert_ne!(decode_hex_line(&a), decode_hex_line(&b));

    let unknown = run_driver(&[&"--emit-evm", &"--emit-evm-object=Missing", &input]);
    assert_eq!(unknown.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&unknown.stderr);
    assert!(
        stderr.contains("EVM object `Missing` not found"),
        "{stderr}"
    );
    assert!(stderr.contains("ADeploy, BDeploy"), "{stderr}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emit_evm_object_requires_emit_evm_and_evm_conflicts_with_other_stdout_outputs() {
    let dir = temp_dir("emit-evm-conflicts");
    let input = dir.join("main.sol");
    fs::write(&input, OBJECT_LESS_MAIN).expect("write source");

    let orphan = run_driver(&[&"--emit-evm-object", &"ADeploy", &input]);
    assert_eq!(orphan.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&orphan.stderr);
    assert!(
        stderr.contains("--emit-evm-object requires --emit-evm"),
        "{stderr}"
    );

    for other in ["--emit-hull", "--emit-yul", "--emit-sonatina"] {
        let output = run_driver(&[&"--emit-evm", &other, &input]);
        assert_eq!(output.status.code(), Some(1), "{other}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("cannot write multiple backend outputs to stdout"),
            "{stderr}"
        );
        assert!(stderr.contains("--emit-evm"), "{stderr}");
        assert!(stderr.contains(other), "{stderr}");
    }

    let _ = fs::remove_dir_all(&dir);
}

/// A loop with a constant trip count and a body large enough that unrolling
/// is a size-for-gas trade rather than a clear win in either direction.
const CONSTANT_TRIP_LOOP: &str = r#"
pragma solcore;

import * from std;
import * from std.dispatch;

contract Looper {
    function run(n: uint256) public returns (uint256) {
        let acc: uint256 = n;
        for (let i: uint256 = uint256(0); i < uint256(8); i = i + uint256(1)) {
            acc = acc * uint256(3) + i;
        }
        return acc;
    }
}
"#;

fn emit_looper(input: &Path, optimize_runs: Option<&str>) -> Vec<u8> {
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut args: Vec<&dyn AsRef<std::ffi::OsStr>> =
        vec![&"--std-root", &std_root, &"--emit-evm", &input];
    if let Some(runs) = &optimize_runs {
        args.push(&"--optimize-runs");
        args.push(runs);
    }
    decode_hex_line(&stdout_of(&run_driver(&args)))
}

#[test]
fn optimize_runs_trades_code_size_for_expected_executions() {
    let dir = temp_dir("optimize-runs-size");
    let input = dir.join("main.sol");
    fs::write(&input, CONSTANT_TRIP_LOOP).expect("write source");

    let default = emit_looper(&input, None);
    assert_eq!(default, emit_looper(&input, None), "output is not stable");

    let low = emit_looper(&input, Some("1"));
    let high = emit_looper(&input, Some("1000000"));
    assert!(
        high.len() > low.len(),
        "many expected runs should unroll the loop: low={}, high={}",
        low.len(),
        high.len()
    );
    let zero = emit_looper(&input, Some("0"));
    assert!(
        high.len() > zero.len(),
        "zero expected runs should minimize size: zero={}, high={}",
        zero.len(),
        high.len()
    );
    assert_ne!(default, low);
    assert_ne!(default, high);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn optimize_runs_accepts_the_equals_form() {
    let dir = temp_dir("optimize-runs-equals");
    let input = dir.join("main.sol");
    fs::write(&input, OBJECT_LESS_MAIN).expect("write source");

    let spaced = stdout_of(&run_driver(&[
        &"--emit-evm",
        &"--optimize-runs",
        &"200",
        &input,
    ]));
    let equals = stdout_of(&run_driver(&[
        &"--emit-evm",
        &"--optimize-runs=200",
        &input,
    ]));
    assert_eq!(spaced, equals);
    decode_hex_line(&spaced);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn optimize_runs_rejects_missing_emit_evm_and_bad_values() {
    let dir = temp_dir("optimize-runs-errors");
    let input = dir.join("main.sol");
    fs::write(&input, OBJECT_LESS_MAIN).expect("write source");

    let cases: [(&[&str], &str); 5] = [
        (
            &["--optimize-runs", "200"],
            "--optimize-runs requires --emit-evm",
        ),
        (
            &["--emit-yul", "--optimize-runs=200"],
            "--optimize-runs requires --emit-evm",
        ),
        (
            &["--emit-evm", "--optimize-runs", "many"],
            "--optimize-runs requires a non-negative integer, got `many`",
        ),
        (
            &["--emit-evm", "--optimize-runs=-1"],
            "--optimize-runs requires a non-negative integer, got `-1`",
        ),
        (
            &["--emit-evm", "--optimize-runs"],
            "--optimize-runs requires N",
        ),
    ];
    for (args, message) in cases {
        let mut command = Command::new(env!("CARGO_BIN_EXE_solcore-driver"));
        let output = command.arg(&input).args(args).output().expect("run driver");
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert!(output.stdout.is_empty(), "{args:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(message), "{args:?}: {stderr}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn opt_level_selects_the_sonatina_level_without_expected_runs() {
    let dir = temp_dir("opt-level");
    let input = dir.join("main.sol");
    fs::write(&input, CONSTANT_TRIP_LOOP).expect("write source");
    let std_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let emit = |level: &[&str]| {
        let mut args: Vec<&dyn AsRef<std::ffi::OsStr>> =
            vec![&"--std-root", &std_root, &"--emit-evm", &input];
        args.extend(level.iter().map(|arg| arg as &dyn AsRef<std::ffi::OsStr>));
        decode_hex_line(&stdout_of(&run_driver(&args)))
    };

    let default = emit(&[]);
    let o2 = emit(&["-O", "2"]);
    assert_ne!(default, o2, "-O 2 should optimize");
    assert!(o2.len() < default.len(), "-O 2 should shrink this contract");
    assert_eq!(emit(&["-O0"]), default, "-O 0 is the default");
    for spelling in [["-O2"], ["--opt-level=2"]] {
        assert_eq!(emit(&spelling), o2, "{spelling:?}");
    }
    assert_eq!(emit(&["--opt-level", "2"]), o2);
    // Expected runs select -O 2 by default, so an explicit -O 2 changes nothing.
    assert_eq!(
        emit(&["--optimize-runs", "1"]),
        emit(&["-O", "2", "--optimize-runs", "1"])
    );
    for level in ["1", "s"] {
        assert!(!emit(&["-O", level]).is_empty(), "-O {level}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn opt_level_errors_follow_sonatina_build() {
    let dir = temp_dir("opt-level-errors");
    let input = dir.join("main.sol");
    fs::write(&input, OBJECT_LESS_MAIN).expect("write source");

    let cases: [(&[&str], &str); 6] = [
        (
            &["--emit-evm", "-O", "0", "--optimize-runs", "5"],
            "--optimize-runs cannot be used with -O 0",
        ),
        (
            &["--emit-evm", "--optimize-runs=5", "-O", "s"],
            "--optimize-runs cannot be used with -O s; use --optimize-runs 0 to minimize deploy size",
        ),
        (
            &["--emit-evm", "-O", "3"],
            "supported build optimization levels are 0, 1, 2, and s",
        ),
        (&["--emit-evm", "-O"], "-O requires LEVEL"),
        (&["-O", "2"], "-O requires --emit-evm"),
        (&["--emit-yul", "--opt-level=2"], "-O requires --emit-evm"),
    ];
    for (args, message) in cases {
        let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg(&input)
            .args(args)
            .output()
            .expect("run driver");
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert!(output.stdout.is_empty(), "{args:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(message), "{args:?}: {stderr}");
    }

    let _ = fs::remove_dir_all(&dir);
}

fn temp_dir(label: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "solcore-driver-{label}-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}
