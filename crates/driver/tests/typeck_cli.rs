use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

#[test]
fn cli_prints_help_and_version() {
    let help = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--help")
        .output()
        .expect("run driver help");
    assert!(help.status.success(), "help failed");
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(stdout.contains("-f, --file FILE"), "{stdout}");
    assert!(stdout.contains("--std-root DIR"), "{stdout}");
    assert!(stdout.contains("--color auto|always|never"), "{stdout}");
    assert!(stdout.contains("--unicode auto|always|never"), "{stdout}");
    assert!(stdout.contains("--diagnostic-width N"), "{stdout}");
    assert!(
        stdout.contains("--diagnostic-format human|short"),
        "{stdout}"
    );
    assert!(
        stdout.contains("--warnings default|always|never|deny"),
        "{stdout}"
    );
    assert!(stdout.contains("-o, --output-dir DIR"), "{stdout}");
    assert!(stdout.contains("--abi"), "{stdout}");
    assert!(stdout.contains("--emit-sonatina[=FILE]"), "{stdout}");
    let evm_help: Vec<_> = stdout
        .lines()
        .filter(|line| line.contains("--evm-version"))
        .collect();
    assert_eq!(evm_help.len(), 1, "{stdout}");
    assert!(evm_help[0].contains("bogota[+EIP|-EIP]"), "{stdout}");
    assert!(evm_help[0].contains("default: osaka"), "{stdout}");
    assert!(
        !stdout.contains("--eip") && !stdout.contains("--no-eip"),
        "{stdout}"
    );
    assert!(
        stdout
            .lines()
            .any(|line| line.contains("--pe-fuel N") && line.contains("default: 8192")),
        "{stdout}"
    );
    assert!(stdout.contains("--pe-depth N"), "{stdout}");
    assert!(stdout.contains("--pe-max-instantiations N"), "{stdout}");
    assert!(stdout.contains("--pe-max-type-nodes N"), "{stdout}");
    assert!(stdout.contains("--root DIR"), "{stdout}");

    let version = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--version")
        .output()
        .expect("run driver version");
    assert!(version.status.success(), "version failed");
    assert_eq!(
        String::from_utf8_lossy(&version.stdout),
        format!("solcore {}\n", env!("CARGO_PKG_VERSION"))
    );
}

#[test]
fn cli_reports_usage_errors_with_exit_code_2() {
    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--definitely-not-a-real-flag")
        .output()
        .expect("run driver usage error");

    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("unknown option"), "{stderr}");
    assert!(stderr.contains("--help"), "{stderr}");
}

#[test]
fn cli_accepts_sol_input_and_rejects_other_source_extensions() {
    let dir = temp_dir("source-extension");
    fs::create_dir_all(&dir).expect("create temp dir");
    let source = "pragma solcore;\nfunction main() returns (word) { return 0; }\n";
    let sol = dir.join("main.sol");
    let solc = dir.join("main.solc");
    let txt = dir.join("main.txt");
    for input in [&sol, &solc, &txt] {
        fs::write(input, source).expect("write source");
    }

    let accepted = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg(&sol)
        .output()
        .expect("run driver with .sol input");
    assert!(
        accepted.status.success(),
        ".sol input failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&accepted.stdout),
        String::from_utf8_lossy(&accepted.stderr)
    );

    for (option, input) in [(None, &solc), (Some("--file"), &txt)] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_solcore-driver"));
        if let Some(option) = option {
            command.arg(option);
        }
        let rejected = command
            .arg(input)
            .output()
            .expect("run driver with invalid source extension");
        assert_eq!(rejected.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            stderr.contains("must use the `.sol` extension"),
            "stderr:\n{stderr}"
        );
        assert!(
            stderr.contains(&input.display().to_string()),
            "stderr:\n{stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_trace_reports_pipeline_summaries_without_verbose_intern_events() {
    let dir = temp_dir("trace-pipeline");
    let output_dir = dir.join("artifacts");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\ncontract C { function main() public returns (word) { return 42; } }\n",
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--trace")
        .arg("--abi")
        .arg("--emit-hull=main.hull")
        .arg("--output-dir")
        .arg(&output_dir)
        .arg(&input)
        .env_remove("RUST_LOG")
        .output()
        .expect("run traced driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "traced driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    for summary in [
        "reachable module loading completed",
        "frontend diagnostics collected",
        "contract ABI collection completed",
        "compiler stage completed",
        "backend pipeline completed",
    ] {
        assert!(stderr.contains(summary), "missing `{summary}`:\n{stderr}");
    }
    assert!(
        !stderr.contains("DidValidateInternedValue"),
        "default trace should omit high-volume intern validation events:\n{stderr}"
    );
    assert!(
        !stderr.contains("salsa::function::execute"),
        "default trace should not enable Salsa's internal target:\n{stderr}"
    );
}

#[test]
fn cli_prints_typeck_mismatch_diagnostic() {
    let stderr = driver_stderr(
        "mismatch",
        "pragma solcore;\nfunction main() returns (word) { return true; }\n",
    );

    assert!(stderr.contains("error[SC0201]"), "stderr:\n{stderr}");
    assert_eq!(
        stderr.matches("error[SC0201]").count(),
        1,
        "expected one SC0201 diagnostic:\n{stderr}"
    );
    assert!(
        stderr.contains("2 | function main() returns (word) { return true; }"),
        "expected source line in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("^^^^ expression has mismatched type"),
        "expected caret label in stderr:\n{stderr}"
    );
}

#[test]
fn cli_prints_short_diagnostics() {
    let dir = temp_dir("short-diagnostic");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return true; }\n",
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .arg("--diagnostic-format=short")
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("main.sol:2:41: error[SC0201]: type mismatch: expected word, found bool"),
        "stderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("function main()"),
        "short output should not include source snippets:\n{stderr}"
    );
}

#[cfg(unix)]
#[test]
fn cli_reports_non_utf8_input_path_without_panic() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt};

    let dir = temp_dir("non-utf8-arg");
    fs::create_dir_all(&dir).expect("create temp dir");
    let root = dir.clone();
    let mut raw = dir.into_os_string().into_vec();
    raw.extend_from_slice(b"/bad-\xff.sol");
    let input = OsString::from_vec(raw);

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg(input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&root);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("failed to read"), "stderr:\n{stderr}");
    assert!(!stderr.contains("panicked"), "stderr:\n{stderr}");
    assert!(
        !stderr.contains("thread 'solcore-compiler'"),
        "stderr:\n{stderr}"
    );
}

#[test]
fn cli_reports_reachable_missing_external_lib_root() {
    let dir = temp_dir("missing-external-root");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let missing = dir.join("missing-ext");
    fs::write(
        &input,
        "pragma solcore;\nimport @pkg.util;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .arg("--external-lib")
        .arg(format!("pkg={}", missing.display()))
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("external library `@pkg` root directory does not exist"),
        "stderr:\n{stderr}"
    );
    assert!(
        stderr.contains(&missing.display().to_string()),
        "stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("note: pass --external-lib pkg=PATH with an existing directory"),
        "stderr:\n{stderr}"
    );
}

#[test]
fn cli_reports_missing_module_at_the_import() {
    let dir = temp_dir("missing-module");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport util.sol;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");
    fs::write(dir.join("util.sol"), "pragma solcore;\n").expect("write dependency");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .arg("--root")
        .arg(&dir)
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("error[SC0109]: import util.sol: file not found")
            && stderr.contains("main.sol:2:8")
            && stderr.contains("module paths leave out the `.sol` extension: write `util`"),
        "stderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("failed to read module"),
        "stderr should report the missing module at the import:\n{stderr}"
    );
}

#[test]
fn cli_explains_the_sol_extension_in_external_library_imports() {
    let dir = temp_dir("external-sol-extension");
    let external = dir.join("external");
    fs::create_dir_all(&external).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport @pkg.util.sol;\nimport @pkg.utli;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");
    fs::write(external.join("util.sol"), "pragma solcore;\n").expect("write dependency");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .arg("--external-lib")
        .arg(format!("pkg={}", external.display()))
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("error[SC0109]: import @pkg.util.sol: file not found")
            && stderr.contains("module paths leave out the `.sol` extension: write `@pkg.util`")
            && stderr.contains("did you mean `@pkg.util`?"),
        "stderr:\n{stderr}"
    );
}

#[test]
fn cli_reports_unreadable_reachable_module_as_io_error() {
    let dir = temp_dir("invalid-utf8-module");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let dependency = dir.join("util.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport util;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");
    fs::write(&dependency, [0xff, 0xfe]).expect("write invalid UTF-8 dependency");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--color=never")
        .arg("--root")
        .arg(&dir)
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("failed to read module `util`")
            && stderr.contains(&dependency.display().to_string())
            && stderr.contains("valid UTF-8"),
        "stderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("file not found") && !stderr.contains("did you mean"),
        "stderr should report the I/O cause, not a missing module:\n{stderr}"
    );
}

#[test]
fn cli_accepts_warning_policy_and_diagnostic_rendering_flags() {
    let dir = temp_dir("warning-policy");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");

    for policy in ["default", "always", "never", "deny"] {
        let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg(format!("--warnings={policy}"))
            .arg("--unicode=never")
            .arg("--diagnostic-width=40")
            .arg(&input)
            .output()
            .expect("run driver");
        assert!(
            output.status.success(),
            "driver failed for --warnings={policy}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let file_flag = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--file")
        .arg(&input)
        .output()
        .expect("run driver");
    assert!(
        file_flag.status.success(),
        "driver failed for --file\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&file_flag.stdout),
        String::from_utf8_lossy(&file_flag.stderr)
    );

    let invalid = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--warnings=loud")
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(invalid.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&invalid.stderr);
    assert!(
        stderr.contains("--warnings must be one of"),
        "stderr:\n{stderr}"
    );
}

#[test]
fn cli_warning_policy_default_prints_warnings() {
    let dir = temp_dir("warning-policy-output");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        r#"pragma solcore;
enum Flag {Off , On}

function pick(x : Flag) returns (word) {
  match (x) {
    case Flag.Off { return 0; }
    case Flag.Off { return 1; }
    default { return 0; }
  }
}
"#,
    )
    .expect("write source");

    let default = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--unicode=never")
        .arg("--diagnostic-format=short")
        .arg(&input)
        .output()
        .expect("run driver");
    assert!(
        default.status.success(),
        "default warning policy failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&default.stdout),
        String::from_utf8_lossy(&default.stderr)
    );
    let stderr = String::from_utf8_lossy(&default.stderr);
    assert!(stderr.contains("warning[SC0303]"), "stderr:\n{stderr}");

    let never = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--warnings=never")
        .arg("--unicode=never")
        .arg("--diagnostic-format=short")
        .arg(&input)
        .output()
        .expect("run driver");
    assert!(
        never.status.success(),
        "never warning policy failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&never.stdout),
        String::from_utf8_lossy(&never.stderr)
    );
    let stderr = String::from_utf8_lossy(&never.stderr);
    assert!(
        !stderr.contains("warning[SC0303]"),
        "stderr should not contain warnings:\n{stderr}"
    );

    let deny = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--warnings=deny")
        .arg("--unicode=never")
        .arg("--diagnostic-format=short")
        .arg(&input)
        .output()
        .expect("run driver");
    assert_eq!(deny.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&deny.stderr);
    assert!(stderr.contains("error[SC0303]"), "stderr:\n{stderr}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_prints_solver_diagnostic_with_obligation_span() {
    let stderr = driver_stderr(
        "solver",
        r#"pragma solcore;
trait C<a> {}
function use<a>(x : a) returns (word) where a: C { return 0; }
function main(x : word) returns (word) { return use(x); }
"#,
    );

    assert!(stderr.contains("error[SC0207]"), "stderr:\n{stderr}");
    assert!(
        stderr.contains("4 | function main(x : word) returns (word) { return use(x); }"),
        "expected source line in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("^^^^^^ constraint originates here"),
        "expected solver caret label in stderr:\n{stderr}"
    );
}

#[test]
fn cli_prints_impl_soundness_diagnostic_with_head_span() {
    let stderr = driver_stderr(
        "impl-soundness",
        r#"pragma solcore;
enum Box<a> {Box(word)}
trait MyClass<a,b> {}
impl<a,b> MyClass<Box<a>,b> {}
"#,
    );

    assert!(stderr.contains("error[SC0212]"), "stderr:\n{stderr}");
    assert!(
        stderr.contains("4 | impl<a,b> MyClass<Box<a>,b> {}"),
        "expected impl source line in stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("^^^^^^^^^^^^^^^^^ impl head does not determine these variables"),
        "expected impl head caret label in stderr:\n{stderr}"
    );
}

#[test]
fn cli_uses_root_override_for_main_library() {
    let dir = temp_dir("root-override");
    let nested = dir.join("nested");
    fs::create_dir_all(&nested).expect("create temp dirs");
    fs::write(
        dir.join("lib.sol"),
        "pragma solcore;\nexport { value };\nfunction value() returns (word) { return 5; }\n",
    )
    .expect("write lib");
    let input = nested.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport lib.lib;\nfunction main() returns (word) { return lib.value(); }\n",
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--root")
        .arg(&dir)
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn cli_uses_explicit_std_root() {
    let dir = temp_dir("explicit-std-root");
    let std_root = dir.join("custom-std");
    let input_dir = dir.join("src");
    fs::create_dir_all(&std_root).expect("create std dir");
    fs::create_dir_all(&input_dir).expect("create input dir");
    write_fake_std(&std_root);
    let input = input_dir.join("main.sol");
    write_fake_std_importer(&input);

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--std-root")
        .arg(&std_root)
        .arg(&input)
        .env_remove("SOLCORE_STD")
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn cli_rejects_missing_std_root_with_actionable_configuration_help() {
    let dir = temp_dir("missing-std-root");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let missing = dir.join("missing-std");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 0; }\n",
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--std-root")
        .arg(&missing)
        .arg(&input)
        .env_remove("SOLCORE_STD")
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("standard library root"),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains("does not exist"), "stderr:\n{stderr}");
    assert!(
        stderr.contains(&missing.display().to_string()),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains("--std-root DIR"), "stderr:\n{stderr}");
    assert!(stderr.contains("SOLCORE_STD"), "stderr:\n{stderr}");
}

#[test]
fn cli_normalizes_parent_components_before_deriving_the_entry_module() {
    let dir = temp_dir("normalized-entry-path");
    let src = dir.join("src");
    fs::create_dir_all(&src).expect("create source directory");
    fs::write(
        src.join("util.sol"),
        "pragma solcore;\nexport { value }; function value() returns (word) { return 9; }\n",
    )
    .expect("write utility module");
    let input = src.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport util; function main() returns (word) { return util.value(); }\n",
    )
    .expect("write source");
    let spelled_with_parent = src.join("..").join("src").join("main.sol");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--root")
        .arg(&dir)
        .arg(&spelled_with_parent)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn copied_binary_resolves_std_next_to_current_exe() {
    let dir = temp_dir("copied-binary-std");
    let input_dir = dir.join("src");
    fs::create_dir_all(&input_dir).expect("create input dir");
    let copied_driver = dir.join("solcore-driver");
    fs::copy(env!("CARGO_BIN_EXE_solcore-driver"), &copied_driver).expect("copy driver");
    write_fake_std(&dir.join("std"));
    let input = input_dir.join("main.sol");
    write_fake_std_importer(&input);

    let output = Command::new(&copied_driver)
        .arg(&input)
        .env_remove("SOLCORE_STD")
        .output()
        .expect("run copied driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(
        output.status.success(),
        "copied driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn cli_emits_yul_to_stdout_and_hull_to_file() {
    let dir = temp_dir("emit-backends");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let output_dir = dir.join("artifacts");
    let hull_output = output_dir.join("main.hull");
    fs::write(
        &input,
        r#"
pragma solcore;
contract C {
  function main() public returns (word) {
    return 42;
  }
}
"#,
    )
    .expect("write source");

    let yul = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--emit-yul")
        .arg(&input)
        .output()
        .expect("run driver yul");
    assert!(
        yul.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&yul.stdout),
        String::from_utf8_lossy(&yul.stderr)
    );
    let yul_stdout = String::from_utf8_lossy(&yul.stdout);
    assert!(yul_stdout.contains("object \"CDeploy\""), "{yul_stdout}");
    assert!(
        yul_stdout.contains("function usr$main_C_main_"),
        "{yul_stdout}"
    );
    assert!(!yul_stdout.contains("dispatch_selector"), "{yul_stdout}");

    let hull = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--output-dir")
        .arg(&output_dir)
        .arg("--emit-hull=main.hull")
        .arg(&input)
        .output()
        .expect("run driver hull");
    assert!(
        hull.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&hull.stdout),
        String::from_utf8_lossy(&hull.stderr)
    );
    let hull_text = fs::read_to_string(&hull_output).expect("read hull output");
    assert!(hull_text.contains("object \"CDeploy\""), "{hull_text}");
    assert!(hull_text.contains("function main_C_main_"), "{hull_text}");
    assert!(!hull_text.contains("dispatch_selector"), "{hull_text}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_emits_sonatina_to_stdout_and_output_dir() {
    let dir = temp_dir("emit-sonatina");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let output_dir = dir.join("artifacts");
    let sonatina_output = output_dir.join("main.sonatina");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 42; }\n",
    )
    .expect("write source");

    let stdout_output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--emit-sonatina")
        .arg(&input)
        .output()
        .expect("run driver Sonatina stdout");
    assert!(
        stdout_output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&stdout_output.stdout),
        String::from_utf8_lossy(&stdout_output.stderr)
    );
    let sonatina_stdout =
        String::from_utf8(stdout_output.stdout).expect("Sonatina output is UTF-8");
    assert!(!sonatina_stdout.trim().is_empty(), "empty Sonatina output");

    let file_output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--output-dir")
        .arg(&output_dir)
        .arg("--emit-sonatina=main.sonatina")
        .arg(&input)
        .output()
        .expect("run driver Sonatina file output");
    assert!(
        file_output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&file_output.stdout),
        String::from_utf8_lossy(&file_output.stderr)
    );
    assert!(file_output.stdout.is_empty(), "unexpected stdout");
    let sonatina_file = fs::read_to_string(&sonatina_output).expect("read Sonatina output");
    assert_eq!(sonatina_file, sonatina_stdout);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_emits_geas_with_both_generator_commits() {
    let dir = temp_dir("emit-geas");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let output_dir = dir.join("artifacts");
    fs::write(
        &input,
        "pragma solcore;\ncontract C { function main() public returns (word) { return 42; } }\n",
    )
    .expect("write source");

    let emit = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg("--output-dir")
            .arg(&output_dir)
            .arg("--emit-geas=main.geas")
            .args(extra)
            .arg(&input)
            .output()
            .expect("run driver geas output")
    };

    let rejected = emit(&["--emit-yul"]);
    assert!(!rejected.status.success(), "{rejected:?}");
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        stderr.contains("--emit-geas requires the Sonatina backend"),
        "{stderr}"
    );
    let path = output_dir.join("main.geas");
    assert!(!path.exists());

    let output = emit(&[]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let listing = fs::read_to_string(&path).expect("read geas output");
    let solcore_commit = option_env!("SOLCORE_GIT_COMMIT")
        .map(|commit| format!(" {commit}"))
        .unwrap_or_default();
    let sonatina_commit = env!("SOLCORE_SONATINA_COMMIT");
    let header = format!(";; Generated by Solcore{solcore_commit} (Sonatina {sonatina_commit})");
    assert_eq!(listing.lines().next(), Some(header.as_str()));
    assert!(listing.contains(";; Embedded section"), "{listing}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_selects_the_evm_version_of_sonatina_output() {
    let dir = temp_dir("evm-version");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 42; }\n",
    )
    .expect("write source");

    let emit = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg("--emit-sonatina")
            .args(extra)
            .arg(&input)
            .output()
            .expect("run driver Sonatina output")
    };

    let default = emit(&[]);
    assert!(default.status.success(), "{default:?}");
    let default = String::from_utf8(default.stdout).expect("UTF-8 output");
    assert!(
        default.contains("target = \"evm-ethereum-osaka\""),
        "{default}"
    );

    for (flags, target) in [
        (&["--evm-version", "bogota"][..], "evm-ethereum-bogota"),
        (&["--evm-version=bogota"][..], "evm-ethereum-bogota"),
        (&["--evm-version=amsterdam"][..], "evm-ethereum-amsterdam"),
        (&["--evm-version", "osaka"][..], "evm-ethereum-osaka"),
    ] {
        let output = emit(flags);
        assert!(output.status.success(), "{flags:?}: {output:?}");
        let ir = String::from_utf8(output.stdout).expect("UTF-8 output");
        assert!(
            ir.contains(&format!("target = \"{target}\"")),
            "{flags:?}\n{ir}"
        );
    }

    for flags in [
        &["--evm-version=cancun"][..],
        &["--evm-version", "bogus"][..],
    ] {
        let output = emit(flags);
        assert_eq!(output.status.code(), Some(2), "{flags:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("--evm-version must be one of osaka, amsterdam, or bogota"),
            "{flags:?}\n{stderr}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_selects_evm_proposals_for_both_backends() {
    let dir = temp_dir("evm-proposals");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let write_source = |body: &str| {
        fs::write(
            &input,
            format!(
                "pragma solcore;\ncontract C {{\n  function main() returns (word) {{\n    let result: word;\n    assembly {{ {body} }}\n    return result;\n  }}\n}}\n"
            ),
        )
        .expect("write source");
    };
    for (backend, trace, copy, delegate, adopt, frames) in [
        (
            "--emit-yul",
            "verbatim_2i_1o(hex\"b6\", 7, 9)",
            "verbatim_4i_0o(hex\"b7\", 1, 2, 3, 4)",
            "verbatim_1i_0o(hex\"a7\", 119)",
            "verbatim_1i_1o(hex\"a7\", 119)",
            "verbatim_1i_1o(hex\"b0\", 8)",
        ),
        (
            "--emit-sonatina",
            "evm_tx_trace 7.i256 9.i256",
            "evm_event_data_copy 1.i256 2.i256 3.i256 4.i256",
            "evm_set_self_delegate 119.i256",
            "evm_set_code_from 119.i256",
            "evm_tx_param 8.i256",
        ),
    ] {
        let emit = |target: &str| {
            Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
                .arg(backend)
                .arg("--diagnostic-format=short")
                .args(["--evm-version", target])
                .arg(&input)
                .output()
                .expect("run compiler")
        };
        let accept = |target, expected: &[&str]| {
            let output = emit(target);
            assert!(output.status.success(), "{backend} {target}: {output:?}");
            let stdout = String::from_utf8_lossy(&output.stdout);
            for text in expected {
                assert!(stdout.contains(text), "{backend} {target}: {stdout}");
            }
        };
        let refuse = |target, status, expected: &str| {
            let output = emit(target);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(status),
                "{backend} {target}: {stderr}"
            );
            assert!(output.stdout.is_empty(), "{backend} {target}: {output:?}");
            assert!(stderr.contains(expected), "{backend} {target}: {stderr}");
            if status == 1 {
                assert!(stderr.contains("main.sol:5:"), "{stderr}");
            }
        };

        for (builtin, body) in [
            ("approve", "approve(0, 0, 3)"),
            ("txparam", "result := txparam(8)"),
            ("framedataload", "result := framedataload(0, 1)"),
            ("framedatacopy", "framedatacopy(0, 0, 32, 1)"),
            ("frameparam", "result := frameparam(1, 2)"),
            ("hasclaim", "result := hasclaim(1, 2, 3)"),
            ("setselfdelegate", "setselfdelegate(119)"),
            ("txtrace", "result := txtrace(7, 9)"),
            ("eventdatacopy", "eventdatacopy(1, 2, 3, 4)"),
            ("setcodefrom", "result := setcodefrom(119)"),
        ] {
            write_source(body);
            let diagnostic = format!("error[SC0450]: builtin `{builtin}` requires bogota");
            refuse("osaka", 1, &diagnostic);
            refuse("amsterdam", 1, &diagnostic);
        }

        write_source("result := txtrace(7, 9) eventdatacopy(1, 2, 3, 4)");
        accept("bogota+7906", &[trace, copy]);
        accept("bogota+7906+8250", &[trace, copy]);
        refuse(
            "bogota",
            1,
            "error[SC0451]: builtin `txtrace` requires EIP-7906; use --evm-version bogota+7906",
        );
        refuse(
            "amsterdam+7906",
            2,
            "error[SC0453]: proposal suffixes require bogota",
        );
        refuse("bogota+1234", 2, "error[SC0453]: unknown EIP-1234");
        refuse("bogota-7906", 2, "error[SC0453]: EIP-7906 is already off");
        refuse("bogota+", 2, "error[SC0453]: expected an EIP number");

        write_source("eventdatacopy(1, 2, 3, 4)");
        refuse(
            "bogota+7906-7906",
            1,
            "error[SC0451]: builtin `eventdatacopy` requires EIP-7906",
        );

        write_source("setselfdelegate(119)");
        accept("bogota", &[delegate]);
        refuse(
            "bogota-7851+8298",
            1,
            "error[SC0451]: builtin `setselfdelegate` requires EIP-7851; use --evm-version bogota",
        );
        write_source("result := setselfdelegate(119)");
        refuse(
            "bogota",
            1,
            "error[SC0445]: inline assembly assignment returns 0 values, expected 1",
        );

        write_source("result := txparam(8)");
        accept("bogota", &[frames]);
        refuse(
            "bogota-8141-7851",
            1,
            "error[SC0451]: builtin `txparam` requires EIP-8141",
        );

        write_source("result := setcodefrom(119)");
        refuse(
            "bogota",
            1,
            "error[SC0451]: builtin `setcodefrom` requires EIP-8298; use --evm-version bogota-7851+8298",
        );
        refuse(
            "bogota+8298",
            2,
            "error[SC0452]: EIP-8298 and EIP-7851 both define opcode 0xa7; write bogota-7851+8298",
        );
        accept("bogota-7851+8298", &[adopt]);

        write_source("pop(txtrace(7, 9)) result := setcodefrom(119)");
        accept("bogota+8298-7851+7906", &[trace, adopt]);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_rejects_multiple_backend_stdout_targets() {
    let dir = temp_dir("multiple-backend-stdout");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 42; }\n",
    )
    .expect("write source");

    for (first, second) in [
        ("--emit-hull", "--emit-yul"),
        ("--emit-hull", "--emit-sonatina"),
        ("--emit-yul", "--emit-sonatina"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg(first)
            .arg(second)
            .arg(&input)
            .output()
            .expect("run driver with conflicting stdout outputs");
        assert_eq!(
            output.status.code(),
            Some(1),
            "{first} + {second} unexpectedly succeeded"
        );
        let stderr = strip_ansi(&String::from_utf8_lossy(&output.stderr));
        assert!(
            stderr.contains("cannot write multiple backend outputs to stdout"),
            "stderr:\n{stderr}"
        );
        assert!(stderr.contains(first), "stderr:\n{stderr}");
        assert!(stderr.contains(second), "stderr:\n{stderr}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_emits_abi_to_output_dir() {
    let dir = temp_dir("emit-abi");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    let output_dir = dir.join("abi");
    let abi_output = output_dir.join("C.abi");
    fs::write(
        &input,
        r#"
pragma solcore;
contract C {
  function main() public returns (word) {
    return 42;
  }
}
"#,
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--abi")
        .arg("-o")
        .arg(&output_dir)
        .arg(&input)
        .output()
        .expect("run driver");
    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let abi = fs::read_to_string(&abi_output).expect("read ABI output");
    assert!(abi.contains("\"name\": \"main\""), "{abi}");
    assert!(abi.contains("\"type\": \"function\""), "{abi}");
    assert!(abi.contains("\"type\": \"uint256\""), "{abi}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_emits_memory_array_return_abi_and_both_backends() {
    let dir = temp_dir("memory-array-return");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        r#"
pragma solcore;
import * from std;
import * from std.dispatch;

contract C {
    function get() public returns (memory<DynArray<address>>) {
        return allocateDynamicArray(@address, 0);
    }
}
"#,
    )
    .expect("write source");

    for backend in ["--emit-yul", "--emit-sonatina"] {
        let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
            .arg(&input)
            .arg("--std-root")
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std"))
            .arg("--abi")
            .arg("-o")
            .arg(&dir)
            .arg(backend)
            .output()
            .expect("run driver");
        assert!(
            output.status.success(),
            "{backend} failed\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let abi: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(dir.join("C.abi")).expect("read ABI"))
                .expect("valid ABI JSON");
        assert_eq!(abi[0]["outputs"][0]["type"], "address[]");
        assert_eq!(abi[0]["outputs"][0]["internalType"], "address[]");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_abi_ignores_reachable_external_library_contracts() {
    let dir = temp_dir("abi-external-scope");
    let external = dir.join("external");
    let output_dir = dir.join("abi");
    fs::create_dir_all(&external).expect("create external root");
    fs::write(
        external.join("token.sol"),
        "pragma solcore;\ncontract ExternalToken { function main() public returns (word) { return 7; } }\n",
    )
    .expect("write external module");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport @pkg.token; contract Local { function main() public returns (word) { return 1; } }\n",
    )
    .expect("write main module");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--abi")
        .arg("--output-dir")
        .arg(&output_dir)
        .arg("--external-lib")
        .arg(format!("pkg={}", external.display()))
        .arg(&input)
        .output()
        .expect("run driver");

    assert!(
        output.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output_dir.join("Local.abi").is_file());
    assert!(!output_dir.join("ExternalToken.abi").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_abi_rejects_colliding_local_contract_filenames_before_writing() {
    let dir = temp_dir("abi-local-collision");
    let output_dir = dir.join("abi");
    fs::create_dir_all(&dir).expect("create temp dir");
    fs::write(
        dir.join("a.sol"),
        "pragma solcore;\ncontract Token { function main() public returns (word) { return 1; } }\n",
    )
    .expect("write first module");
    fs::write(
        dir.join("b.sol"),
        "pragma solcore;\ncontract Token { function main() public returns (word) { return 2; } }\n",
    )
    .expect("write second module");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nimport a; import b; function main() returns (word) { return 0; }\n",
    )
    .expect("write main module");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--abi")
        .arg("--output-dir")
        .arg(&output_dir)
        .arg(&input)
        .output()
        .expect("run driver");

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("cannot emit `Token.abi`"),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains("both"), "stderr:\n{stderr}");
    assert!(stderr.contains("`a`"), "stderr:\n{stderr}");
    assert!(stderr.contains("`b`"), "stderr:\n{stderr}");
    assert!(!output_dir.join("Token.abi").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_renders_backend_diagnostics_with_stable_codes() {
    let dir = temp_dir("backend-diagnostic");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        r#"
pragma solcore;
import {string} from std;
contract C {
  function main() public returns (string) {
    return "nope";
  }
}
"#,
    )
    .expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--emit-hull")
        .arg("--color=never")
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert_eq!(output.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("error[SC0411]"), "stderr:\n{stderr}");
    assert!(
        stderr.contains("runtime lowering cannot represent `string` in return type of `main`"),
        "stderr:\n{stderr}"
    );
    assert!(!stderr.contains("IntegerErasure {"), "stderr:\n{stderr}");
    assert!(
        !stderr.contains("specialization failed"),
        "stderr:\n{stderr}"
    );
}

#[test]
fn cli_partial_evaluation_fuel_is_configurable() {
    let dir = temp_dir("configurable-pe-fuel");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        r#"
pragma solcore;
import * from std;
function g2() returns (word) { return 1; }
function g1() returns (word) { return g2() + g2(); }
function g0() returns (word) { return g1() + g1(); }
contract C { function main() returns (word) { return g0(); } }
"#,
    )
    .expect("write source");

    let exhausted = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--pe-fuel=3")
        .arg("--emit-hull")
        .arg("--color=never")
        .arg(&input)
        .output()
        .expect("run low-fuel driver");
    assert_eq!(exhausted.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&exhausted.stderr);
    assert!(stderr.contains("fuel exhausted"), "stderr:\n{stderr}");
    assert!(stderr.contains("--pe-fuel"), "stderr:\n{stderr}");

    let enough = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--pe-fuel=64")
        .arg("--emit-hull")
        .arg(&input)
        .output()
        .expect("run higher-fuel driver");
    assert!(
        enough.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&enough.stdout),
        String::from_utf8_lossy(&enough.stderr)
    );

    let invalid = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--pe-depth=0")
        .arg(&input)
        .output()
        .expect("run invalid resource limit");
    assert_eq!(invalid.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&invalid.stderr).contains("positive integer"),
        "stderr:\n{}",
        String::from_utf8_lossy(&invalid.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_emit_yul_requires_one_top_level_object_or_selection() {
    let dir = temp_dir("emit-yul-multi-object");
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(
        &input,
        r#"
pragma solcore;
contract A {
  function main() public returns (word) { return 1; }
}

contract B {
  function main() public returns (word) { return 2; }
}
"#,
    )
    .expect("write source");

    let multi = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--emit-yul")
        .arg(&input)
        .output()
        .expect("run driver yul");
    assert!(
        !multi.status.success(),
        "driver unexpectedly succeeded\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&multi.stdout),
        String::from_utf8_lossy(&multi.stderr)
    );
    let stderr = strip_ansi(&String::from_utf8_lossy(&multi.stderr));
    assert!(
        stderr.contains("strict-assembly output requires one top-level object"),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains("ADeploy"), "stderr:\n{stderr}");
    assert!(stderr.contains("BDeploy"), "stderr:\n{stderr}");

    let selected = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg("--emit-yul")
        .arg("--emit-yul-object=ADeploy")
        .arg(&input)
        .output()
        .expect("run driver selected yul");
    assert!(
        selected.status.success(),
        "driver failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&selected.stdout),
        String::from_utf8_lossy(&selected.stderr)
    );
    let yul = String::from_utf8_lossy(&selected.stdout);
    assert!(yul.contains("object \"ADeploy\""), "{yul}");
    assert!(!yul.contains("object \"BDeploy\""), "{yul}");

    let _ = fs::remove_dir_all(&dir);
}

fn driver_stderr(label: &str, source: &str) -> String {
    let dir = temp_dir(label);
    fs::create_dir_all(&dir).expect("create temp dir");
    let input = dir.join("main.sol");
    fs::write(&input, source).expect("write source");

    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .arg(&input)
        .output()
        .expect("run driver");

    let _ = fs::remove_dir_all(&dir);

    assert!(!output.status.success(), "driver unexpectedly succeeded");
    strip_ansi(&String::from_utf8_lossy(&output.stderr))
}

fn write_fake_std(std_root: &Path) {
    fs::create_dir_all(std_root).expect("create fake std root");
    fs::write(
        std_root.join("std.sol"),
        "pragma solcore;\nexport { solcoreTempStdValue };\nfunction solcoreTempStdValue() returns (word) { return 7; }\n",
    )
    .expect("write fake std");
}

fn write_fake_std_importer(path: &Path) {
    fs::write(
        path,
        "pragma solcore;\nimport std;\nfunction main() returns (word) { return std.solcoreTempStdValue(); }\n",
    )
    .expect("write fake std importer");
}

fn temp_dir(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "solcore-driver-typeck-{label}-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time after epoch")
            .as_nanos()
    ))
}

fn strip_ansi(input: &str) -> String {
    let mut output = String::new();
    let mut chars = input.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\u{1b}' && chars.peek() == Some(&'[') {
            chars.next();
            for code in chars.by_ref() {
                if ('@'..='~').contains(&code) {
                    break;
                }
            }
        } else {
            output.push(ch);
        }
    }
    output
}
