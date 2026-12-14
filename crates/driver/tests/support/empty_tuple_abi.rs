use std::{fs, path::Path, process::Command};

use serde_json::{Value, json};

fn emit_abi(fixture: &str, contract: &str) -> Value {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = tempfile::tempdir().unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_solcore"))
        .args(["--abi", "--std-root"])
        .arg(root.join("std"))
        .arg("-o")
        .arg(dir.path())
        .arg(root.join("tests/e2e").join(fixture).join("main.sol"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&fs::read(dir.path().join(format!("{contract}.abi"))).unwrap()).unwrap()
}

#[test]
fn constructor_components_do_not_require_a_dispatch_import() {
    let abi = emit_abi("abi-empty-tuple-constructor-manual", "C");
    let constructor = abi
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["type"] == "constructor")
        .unwrap();
    let fields = &constructor["inputs"][0]["components"];
    assert_eq!(fields[0]["type"], "uint256");
    assert_eq!(
        fields[1],
        json!({"internalType":"tuple","name":"","type":"tuple","components":[]})
    );
}

#[test]
fn empty_lists_and_zero_byte_values_have_distinct_json_shapes() {
    let abi = emit_abi("abi-empty-tuple-values", "UnitValues");
    let method = |name| {
        abi.as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["name"] == name)
            .unwrap()
    };
    let unit = json!({"internalType":"tuple","name":"","type":"tuple","components":[]});
    for name in ["absent", "zero", "sole"] {
        assert_eq!(method(name)["inputs"], json!([]));
        assert_eq!(method(name)["outputs"], json!([]));
    }
    assert_eq!(method("whole")["inputs"][0]["components"], json!([]));
    assert_eq!(method("whole")["outputs"], json!([unit]));
    assert_eq!(method("many")["outputs"][0], unit);
    assert_eq!(method("f")["outputs"][0]["components"][1], unit);
    assert_eq!(method("units")["inputs"][0]["type"], "tuple[]");
    assert_eq!(method("units")["inputs"][0]["components"], json!([]));
}

#[test]
fn nominal_constructor_fields_do_not_require_a_dispatch_import() {
    let abi = emit_abi("abi-method-fields-constructor", "C");
    assert_eq!(abi[0]["type"], "constructor");
    assert_eq!(
        abi[0]["inputs"],
        json!([{
            "components": [
                {"internalType":"uint256","name":"","type":"uint256"},
                {"components":[],"internalType":"tuple","name":"","type":"tuple"}
            ],
            "internalType":"struct Row",
            "name":"row",
            "type":"tuple"
        }])
    );
}
