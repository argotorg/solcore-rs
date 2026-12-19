//! A run that fails writes nothing: no SAIL document, ABI file or backend
//! output, and none that an earlier run wrote is replaced.

use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    process::Command,
    sync::atomic::{AtomicU32, Ordering},
    thread,
};

/// A contract whose helper covers every word, and the same helper without its
/// default clause, which the specializer refuses.
fn source(complete: bool) -> String {
    let default = if complete {
        "default { return 0; }"
    } else {
        ""
    };
    format!(
        r#"pragma solcore;
import * from std;
import * from std.dispatch;

function pick(x: word) returns (word) {{
    match (x) {{
        case comptime 1 {{ return 1; }}
        {default}
    }}
}}

contract Picker {{
    function run() public returns (uint256) {{
        let x: word;
        assembly {{ x := calldataload(4) }}
        return uint256(pick(x));
    }}
}}
"#
    )
}

const OUTPUTS: [&str; 5] = [
    "--emit-sail",
    "--abi",
    "--emit-yul=out.yul",
    "--emit-sonatina=out.son",
    "--emit-hull=out.hull",
];

fn run(dir: &Path, input: &Path, flags: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_solcore"))
        .args(flags)
        .args(["-o", ".", "--color=never"])
        .arg(input)
        .current_dir(dir)
        .output()
        .expect("run solcore")
}

fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    fs::read_dir(dir)
        .expect("read output dir")
        .map(|entry| {
            let entry = entry.expect("output dir entry");
            (
                entry.file_name().to_string_lossy().into_owned(),
                fs::read(entry.path()).expect("read output"),
            )
        })
        .collect()
}

#[test]
fn a_run_that_fails_writes_no_output_and_keeps_the_earlier_ones() {
    let sources = tempfile::tempdir().expect("create source dir");
    let complete = sources.path().join("complete.sol");
    let incomplete = sources.path().join("incomplete.sol");
    fs::write(&complete, source(true)).expect("write source");
    fs::write(&incomplete, source(false)).expect("write source");

    let earlier = tempfile::tempdir().expect("create output dir");
    let output = run(earlier.path(), &complete, &OUTPUTS);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let written = files(earlier.path());
    assert_eq!(
        written.keys().collect::<Vec<_>>(),
        [
            "Picker.abi",
            "main.sail.json",
            "out.hull",
            "out.son",
            "out.yul",
            "std.sail.json"
        ]
    );

    // Every set of output flags, in an empty directory; all of them, also in
    // one that holds the earlier run's outputs.
    let fails = |dir: &Path, flags: &[&str]| {
        let before = files(dir);
        let output = run(dir, &incomplete, flags);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{flags:?}: {stderr}");
        assert!(stderr.contains("error[SC0302]"), "{flags:?}: {stderr}");
        assert!(!stderr.contains("SAIL document:"), "{flags:?}: {stderr}");
        assert!(output.stdout.is_empty(), "{flags:?}: wrote to stdout");
        assert!(files(dir) == before, "{flags:?}: changed the outputs");
    };
    // The sets are independent, so they run side by side.
    let sets = 1u32 << OUTPUTS.len();
    let next = AtomicU32::new(1);
    thread::scope(|scope| {
        for _ in 0..thread::available_parallelism().map_or(1, usize::from) {
            scope.spawn(|| {
                loop {
                    let mask = next.fetch_add(1, Ordering::Relaxed);
                    if mask >= sets {
                        break;
                    }
                    let flags = OUTPUTS
                        .iter()
                        .enumerate()
                        .filter(|(bit, _)| mask & (1 << bit) != 0)
                        .map(|(_, flag)| *flag)
                        .collect::<Vec<_>>();
                    fails(
                        tempfile::tempdir().expect("create output dir").path(),
                        &flags,
                    );
                }
            });
        }
    });
    let dir = tempfile::tempdir().expect("create output dir");
    for (name, content) in &written {
        fs::write(dir.path().join(name), content).expect("copy output");
    }
    fails(dir.path(), &OUTPUTS);

    // A backend that fails after specialization: Yul of two contracts needs one
    // of them selected.
    let two = sources.path().join("two.sol");
    fs::write(
        &two,
        "pragma solcore;
contract A { function main() public returns (word) { return 1; } }
contract B { function main() public returns (word) { return 2; } }
",
    )
    .expect("write source");
    let dir = tempfile::tempdir().expect("create output dir");
    let output = run(dir.path(), &two, &OUTPUTS);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("requires one top-level object"), "{stderr}");
    assert!(
        files(dir.path()).is_empty(),
        "wrote {:?}",
        files(dir.path()).keys()
    );
}
