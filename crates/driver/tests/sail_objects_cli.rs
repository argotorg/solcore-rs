//! `--emit-sail-objects`: the post-link sidecar beside the SAIL documents.
//!
//! The sidecar's bytes come from solc. The tests take it from `SOLC`, else
//! `/opt/homebrew/bin/solc`, as the Yul E2E tests do, and run offline; without
//! one they skip, unless `E2E_REQUIRED` is set.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

const ADDRESS: &str = "0x0000000000000000000000000000000000001234";

#[test]
fn nonpayable_ctor_runs_its_runtime_from_offset_43() {
    let Some(solc) = solc() else { return };
    let sidecar = emit(&solc, &e2e("nonpayable-ctor"), &[]);
    let contract = only_contract(&sidecar, "main:main.NonPayableCtor");
    assert_eq!(
        contract["deploy"],
        "main:main.NonPayableCtor.$solcore$constructor$start"
    );
    assert_eq!(
        contract["runtime"],
        "main:main.NonPayableCtor.$solcore$dispatch$main"
    );
    let creation = &contract["sections"]["creation"];
    let runtime = &contract["sections"]["runtime"];
    assert_eq!(
        extents(creation),
        [
            ("self", "NonPayableCtorDeploy", 0, 217),
            ("object", "NonPayableCtor", 43, 174),
        ]
    );
    assert_eq!(extents(runtime), [("self", "NonPayableCtor", 0, 174)]);
    assert_eq!(bytes(creation).len(), 217);
    assert_eq!(bytes(runtime).len(), 174);
    for section in [creation, runtime] {
        for list in ["data", "patches", "immutables", "links"] {
            assert_eq!(section[list], Value::Array(Vec::new()), "{list}");
        }
    }
}

#[test]
fn constructor_arguments_are_not_part_of_the_creation_section() {
    let Some(solc) = solc() else { return };
    let input = e2e("abi-constructor-bounds");
    let sidecar = emit(&solc, &input, &[]);
    let contract = only_contract(&sidecar, "main:main.ConstructorBounds");
    let creation = &contract["sections"]["creation"];
    let length = bytes(creation).len();
    let [(_, _, 0, size), (_, _, offset, runtime)] = extents(creation)[..] else {
        panic!("a creation section has its own extent and its runtime's");
    };
    // The section ends with its runtime object; arguments follow it only when run.
    assert_eq!((size, offset + runtime), (length, length));
}

#[test]
fn immutable_sites_and_library_references_are_recorded() {
    let Some(solc) = solc() else { return };
    let input = fixture("probe");
    let link = format!("lib.sol:L={ADDRESS}");
    let bound = emit(&solc, &input, &["--link-library", &link]);
    let contract = only_contract(&bound, "main:main.Probe");
    let creation = &contract["sections"]["creation"];
    let runtime = &contract["sections"]["runtime"];
    let offset = extents(creation)[1].2;
    let sites = sites(&runtime["immutables"], "key");
    assert_eq!(sites.len(), 2, "two loads of one key, two sites");
    assert_eq!(creation["template"], "Probe");
    assert_eq!(creation["patches"], runtime["immutables"]);
    let [runtime_link] = &sites_of_library(runtime)[..] else {
        panic!("one library site in the runtime section");
    };
    assert_eq!(sites_of_library(creation), [runtime_link + offset]);
    for section in [creation, runtime] {
        assert_eq!(section["links"][0]["address"], ADDRESS);
    }

    let unbound = emit(&solc, &input, &[]);
    let contract = only_contract(&unbound, "main:main.Probe");
    let unbound_runtime = &contract["sections"]["runtime"];
    assert_eq!(unbound_runtime["links"][0]["address"], Value::Null);
    assert_eq!(unbound_runtime["immutables"], runtime["immutables"]);
    let mut expected = bytes(runtime);
    expected[*runtime_link..runtime_link + 20].fill(0);
    assert_eq!(bytes(unbound_runtime), expected);
}

#[test]
fn minierc20_sidecar_names_its_golden_document() {
    let Some(solc) = solc() else { return };
    let dir = tempfile::tempdir().unwrap();
    let output = run(&solc, &e2e("128minierc20"), &[], dir.path());
    assert_success(&output);
    let goldens = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sail");
    for (written, golden) in [
        ("main.sail.json", "128minierc20.sail.json"),
        ("std.sail.json", "std.sail.json"),
    ] {
        assert_eq!(
            fs::read_to_string(dir.path().join(written)).unwrap(),
            fs::read_to_string(goldens.join(golden)).unwrap(),
            "{written} differs from its golden file with the sidecar on"
        );
    }
    let main: Value =
        serde_json::from_str(&fs::read_to_string(dir.path().join("main.sail.json")).unwrap())
            .unwrap();
    let sidecar = read_sidecar(dir.path());
    let contract = only_contract(&sidecar, "main:main.MiniERC20");
    assert_eq!(contract["document"]["library"], "main");
    assert_eq!(contract["document"]["hash"], main["hash"]);
}

#[test]
fn a_program_without_contracts_has_none() {
    let Some(solc) = solc() else { return };
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("main.sol");
    fs::write(
        &input,
        "pragma solcore;\nfunction main() returns (word) { return 0; }\n",
    )
    .unwrap();
    let sidecar = emit(&solc, &input, &[]);
    assert_eq!(sidecar["contracts"], Value::Array(Vec::new()));
}

#[test]
fn a_missing_solc_is_an_error_and_writes_no_sidecar() {
    let dir = tempfile::tempdir().unwrap();
    let missing = dir.path().join("no-solc");
    let output = run(&missing, &e2e("nonpayable-ctor"), &[], dir.path());
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("assembles the Yul objects with solc") && stderr.contains("--solc PATH"),
        "{stderr}"
    );
    // The run fails, so it writes neither the sidecar nor the documents it names.
    for file in ["sail-objects.json", "main.sail.json", "std.sail.json"] {
        assert!(!dir.path().join(file).exists(), "{file}");
    }
}

#[test]
fn the_sonatina_backend_and_stray_options_are_refused() {
    let input = e2e("nonpayable-ctor");
    for (args, message) in [
        (
            &["--emit-sail-objects=sonatina"][..],
            "--emit-sail-objects=sonatina is not supported",
        ),
        (
            &["--solc", "solc"][..],
            "--solc requires --emit-sail-objects",
        ),
        (
            &["--emit-sail-objects", "--link-library", "L=0x00"][..],
            "--link-library must be SOURCE:NAME=ADDRESS",
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_solcore"))
            .args(args)
            .arg(&input)
            .output()
            .unwrap();
        assert!(!output.status.success(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(message),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn a_binding_that_no_contract_spells_is_an_error() {
    let Some(solc) = solc() else { return };
    let dir = tempfile::tempdir().unwrap();
    let link = format!("lib.sol:M={ADDRESS}");
    let output = run(
        &solc,
        &fixture("probe"),
        &["--link-library", &link],
        dir.path(),
    );
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("binds `lib.sol:M`, which no contract's `linkersymbol` spells")
    );
    assert!(!dir.path().join("sail-objects.json").exists());
}

fn solc() -> Option<PathBuf> {
    let solc =
        env::var_os("SOLC").map_or_else(|| PathBuf::from("/opt/homebrew/bin/solc"), PathBuf::from);
    let available = Command::new(&solc)
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success());
    if available {
        return Some(solc);
    }
    let message = format!(
        "solc not found at {}; set SOLC=/path/to/solc",
        solc.display()
    );
    assert!(env::var_os("E2E_REQUIRED").is_none(), "{message}");
    eprintln!("skipping the object sidecar test: {message}");
    None
}

fn e2e(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../tests/e2e/{name}/main.sol"))
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("tests/fixtures/sail_objects/{name}/main.sol"))
}

fn run(solc: &Path, input: &Path, args: &[&str], dir: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_solcore"))
        .args(["--emit-sail-objects", "--color=never", "--std-root"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std"))
        .arg("--solc")
        .arg(solc)
        .args(args)
        .arg("--output-dir")
        .arg(dir)
        .arg(input)
        .output()
        .unwrap()
}

fn assert_success(output: &Output) {
    assert!(
        output.status.success(),
        "exited with {}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

fn emit(solc: &Path, input: &Path, args: &[&str]) -> Value {
    let dir = tempfile::tempdir().unwrap();
    assert_success(&run(solc, input, args, dir.path()));
    read_sidecar(dir.path())
}

/// Reads the sidecar and checks what every sidecar must hold.
fn read_sidecar(dir: &Path) -> Value {
    let sidecar: Value =
        serde_json::from_str(&fs::read_to_string(dir.join("sail-objects.json")).unwrap()).unwrap();
    assert_eq!(sidecar["format"], "solcore.sail-objects/1");
    for contract in sidecar["contracts"].as_array().unwrap() {
        check_contract(contract);
    }
    sidecar
}

/// Every extent and site lies inside the recorded bytes, each bound library's
/// address is at its sites and an unbound one's sites are zero, and the creation
/// section holds the runtime section at the runtime's extent outside its
/// immutable sites.
fn check_contract(contract: &Value) {
    let creation = &contract["sections"]["creation"];
    let runtime = &contract["sections"]["runtime"];
    for section in [creation, runtime] {
        let bytes = bytes(section);
        let extents = extents(section);
        assert_eq!(extents[0], ("self", last(section), 0, bytes.len()));
        for &(_, name, offset, size) in &extents {
            assert!(offset + size <= bytes.len(), "extent {name}");
        }
        for datum in section["data"].as_array().unwrap() {
            let offset = usize::try_from(datum["offset"].as_u64().unwrap()).unwrap();
            assert!(offset + datum["bytes"].as_str().unwrap().len() / 2 <= bytes.len());
        }
        for key in section["immutables"].as_array().unwrap() {
            for site in sites(&section["immutables"], key["key"].as_str().unwrap()) {
                assert!(site + 32 <= bytes.len(), "immutable site {site}");
            }
        }
        for link in section["links"].as_array().unwrap() {
            let address = link["address"]
                .as_str()
                .map_or_else(|| vec![0; 20], |address| decode(&address[2..]));
            for site in link["sites"].as_array().unwrap() {
                let site = usize::try_from(site.as_u64().unwrap()).unwrap();
                assert_eq!(bytes[site..site + 20], address[..], "library site {site}");
            }
        }
    }

    let template = creation["template"].as_str().unwrap();
    assert_eq!(template, last(runtime));
    let mut path = creation["path"].as_array().unwrap().clone();
    path.push(Value::from(template));
    assert_eq!(runtime["path"], Value::Array(path));
    let (_, _, offset, size) = *extents(creation)
        .iter()
        .find(|extent| extent.1 == template)
        .unwrap();
    let runtime_bytes = bytes(runtime);
    assert_eq!(size, runtime_bytes.len());
    for patch in creation["patches"].as_array().unwrap() {
        for site in patch["sites"].as_array().unwrap() {
            assert!(usize::try_from(site.as_u64().unwrap()).unwrap() + 32 <= size);
        }
    }
    let patched = runtime["immutables"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|key| key["sites"].as_array().unwrap())
        .map(|site| usize::try_from(site.as_u64().unwrap()).unwrap())
        .collect::<Vec<_>>();
    let embedded = &bytes(creation)[offset..offset + size];
    for (index, (outer, inner)) in embedded.iter().zip(&runtime_bytes).enumerate() {
        if !patched
            .iter()
            .any(|&site| (site..site + 32).contains(&index))
        {
            assert_eq!(outer, inner, "runtime byte {index}");
        }
    }
}

fn only_contract<'a>(sidecar: &'a Value, name: &str) -> &'a Value {
    let [contract] = sidecar["contracts"].as_array().unwrap().as_slice() else {
        panic!("one contract");
    };
    assert_eq!(contract["contract"], name);
    contract
}

fn last(section: &Value) -> &str {
    section["path"]
        .as_array()
        .unwrap()
        .last()
        .unwrap()
        .as_str()
        .unwrap()
}

fn bytes(section: &Value) -> Vec<u8> {
    decode(section["bytes"].as_str().unwrap())
}

fn decode(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|index| u8::from_str_radix(&hex[index..index + 2], 16).unwrap())
        .collect()
}

fn extents(section: &Value) -> Vec<(&str, &str, usize, usize)> {
    section["extents"]
        .as_array()
        .unwrap()
        .iter()
        .map(|extent| {
            (
                extent["kind"].as_str().unwrap(),
                extent["name"].as_str().unwrap(),
                usize::try_from(extent["offset"].as_u64().unwrap()).unwrap(),
                usize::try_from(extent["size"].as_u64().unwrap()).unwrap(),
            )
        })
        .collect()
}

/// The sites of `key` in a list of immutables.
fn sites(list: &Value, key: &str) -> Vec<usize> {
    let entry = list
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["key"] == key)
        .unwrap();
    entry["sites"]
        .as_array()
        .unwrap()
        .iter()
        .map(|site| usize::try_from(site.as_u64().unwrap()).unwrap())
        .collect()
}

fn sites_of_library(section: &Value) -> Vec<usize> {
    let [link] = section["links"].as_array().unwrap().as_slice() else {
        panic!("one library");
    };
    assert_eq!(link["name"], "lib.sol:L");
    link["sites"]
        .as_array()
        .unwrap()
        .iter()
        .map(|site| usize::try_from(site.as_u64().unwrap()).unwrap())
        .collect()
}
