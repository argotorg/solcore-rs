use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use dir_test::{Fixture, dir_test};
use serde_json::Value;

#[path = "support/sail.rs"]
mod sail;

#[test]
fn only_the_current_flag_emits_sail_documents() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(&entry, "pragma solcore;\n").unwrap();
    let previous_flag = concat!("--emit-", "k");
    let output = Command::new(env!("CARGO_BIN_EXE_solcore"))
        .arg(previous_flag)
        .arg(&entry)
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains(&format!("unknown option `{previous_flag}`"))
    );
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    assert_eq!(main["format"], "solcore.sail/1");
}

#[test]
fn the_std_root_as_an_entry_retains_its_intrinsics() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/std.sol");
    let docs = emit_sail_documents(&path);
    check_sail_documents(&docs);
}

#[test]
fn ownable_matches_golden_documents() {
    check_golden_documents("ownable");
}

#[test]
fn minierc20_matches_golden_documents() {
    check_golden_documents("128minierc20");
}

#[test]
fn lexical_member_writes_match_their_sail_document() {
    let input =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sail/member_write/main.sol");
    let docs = emit_sail_documents(&input);
    assert_eq!(
        docs["main.sail.json"],
        include_str!("fixtures/sail/member_write/main.sail.json")
    );
    check_sail_documents(&docs);
}

#[test]
fn constructor_argument_copy_keeps_assembly_bindings_distinct() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
contract C { constructor(x: word) {} }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let copy = doc["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["origin"]["generated"]["kind"] == "ContractConstructorCopyArguments")
        .unwrap();
    let body = copy["body"].as_array().unwrap();
    let offset = &body[1];
    assert_eq!(offset["k"], "let");
    assert_eq!(offset["name"], "memoryDataOffset");
    let id = offset["local"].as_u64().unwrap();
    let offset_read = serde_json::json!({"k":"local","local":id,"name":"memoryDataOffset"});
    let yul = |name: &str| serde_json::json!({"k":"yul","yul":name});

    let assembly = &body[2]["body"];
    for (i, name) in [(0, "programSize"), (1, "argSize"), (3, "payloadOffset")] {
        assert_eq!(assembly[i]["k"], "let");
        assert_eq!(assembly[i]["names"], serde_json::json!([{"yul":name}]));
    }
    assert_eq!(assembly[1]["init"]["args"][1], yul("programSize"));
    assert_eq!(
        assembly[2]["names"],
        serde_json::json!([{"local":id,"name":"memoryDataOffset"}])
    );
    assert_eq!(assembly[3]["init"]["args"][0], offset_read);
    assert_eq!(
        assembly[4]["e"]["args"][1]["args"],
        serde_json::json!([yul("payloadOffset"), yul("argSize")])
    );
    assert_eq!(
        assembly[5]["e"]["args"],
        serde_json::json!([offset_read, yul("argSize")])
    );
    assert_eq!(assembly[6]["e"]["name"]["opcode"], "codecopy");
    assert_eq!(
        assembly[6]["e"]["args"],
        serde_json::json!([yul("payloadOffset"), yul("programSize"), yul("argSize")])
    );
}

#[test]
fn assembly_bindings_can_shadow_a_source_parameter_in_sibling_blocks() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
function f(x: word) returns (word) {
    assembly {
        { let x := x  x := add(x, 1) }
        { let x := x  x := add(x, 2) }
        x := add(x, 3)
    }
    return x;
}
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let assembly = &doc["functions"][0]["body"][0]["body"];
    let param = serde_json::json!({"k":"param","index":0,"name":"x"});
    for block in [&assembly[0]["body"], &assembly[1]["body"]] {
        assert_eq!(block[0]["init"], param);
        assert_eq!(block[0]["names"], serde_json::json!([{"yul":"x"}]));
        assert_eq!(block[1]["names"], serde_json::json!([{"yul":"x"}]));
        assert_eq!(
            block[1]["value"]["args"][0],
            serde_json::json!({"k":"yul","yul":"x"})
        );
    }
    assert_eq!(
        assembly[2]["names"],
        serde_json::json!([{"index":0,"name":"x"}])
    );
    assert_eq!(assembly[2]["value"]["args"][0], param);
}

#[test]
fn same_block_yul_rebinding_is_visible_after_the_initializer() {
    let input = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../wasm/tests/fixtures/execution/yul_same_block_rebinding/main.sol");
    let docs = emit_sail_documents(&input);
    check_sail_documents(&docs);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let assembly = &doc["functions"][0]["body"][1]["body"];
    let name = serde_json::json!([{"yul": "x"}]);
    assert_eq!(assembly[0]["names"], name);
    assert_eq!(assembly[1]["names"], name);
    assert_eq!(
        assembly[2]["value"],
        serde_json::json!({"k":"yul","yul":"x"})
    );
}

#[test]
fn resolved_bodies_retain_the_selected_calls_and_single_evaluation() {
    let input =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/e2e/sail-resolved-bodies/main.sol");
    let docs = emit_sail_documents(&input);
    check_sail_documents(&docs);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = doc["functions"].as_array().unwrap();
    for f in functions {
        assert!(f["body"].is_array(), "{}: {}", f["name"], f["refused"]);
    }
    let body = |suffix: &str| {
        &functions
            .iter()
            .find(|f| f["name"] == format!("main:main.{suffix}"))
            .unwrap()["body"]
    };
    let closure = &body("captured")[0];
    assert_eq!(
        closure["ty"],
        serde_json::json!({"fn":{"params":[],"ret":{"builtin":"word"}}})
    );
    assert_eq!(closure["init"]["k"], "lambda");
    assert_eq!(closure["ty"], closure["init"]["ty"]);
    assert_eq!(closure["init"]["body"][0]["value"]["name"], "x");
    assert_eq!(
        body("aliased")[0]["ty"],
        serde_json::json!({"builtin":"word"})
    );
    assert_eq!(body("minimum")[0]["value"]["int"], "-128");

    let block = &body("bump")[0]["body"];
    assert_eq!(block[1]["init"]["callee"]["name"], "main:main.next");
    let call = &block[2]["e"];
    assert_eq!(call["callee"]["name"], "std:std.assignRef");
    assert_eq!(call["args"][0]["callee"]["name"], "std:std.lidx");
    let read = &call["args"][1]["means"]["args"][0];
    assert_eq!(read["callee"]["name"], "std:std.ridx");
    assert_eq!(read["args"], call["args"][0]["args"]);
    assert_eq!(read["args"][1]["local"], block[1]["local"]);
    assert_eq!(
        body("bump").to_string().matches("main:main.next").count(),
        1
    );

    let block = &body("increment")[0]["body"];
    assert_eq!(block[0]["init"]["callee"]["name"], "std:std.lidx");
    let store = &block[1]["e"];
    assert_eq!(store["callee"]["name"], "std:std.assignRef");
    let load = &store["args"][1]["means"]["args"][0];
    assert_eq!(load["callee"]["method"], "load");
    assert_eq!(load["args"][0], store["args"][0]);
    assert_eq!(body("length")[0]["value"]["callee"]["method"], "length");
    assert_eq!(body("Written.setCell")[0]["e"]["callee"]["method"], "write");
    assert_eq!(
        body("impl#Child<Table>.callParent")[0]["value"]["callee"]["evidence"],
        serde_json::json!({"super":{"of":{"impl":"main:main.impl#Child<Table>","tyArgs":[],"sub":[]},"index":0}})
    );
}

/// Each subexpression of a compound assignment's place, and of a plain
/// assignment's, occurs in a function's document as often as in its source,
/// at every place form of the two inputs; their e2e results show the compiled
/// code evaluating it once as well.
#[test]
fn compound_places_keep_each_effect_once() {
    const EFFECTS: [&str; 10] = [
        "at",
        "wordAt",
        "value",
        "same",
        "sameRows",
        "sameSlots",
        "sameWrap",
        "sameHandle",
        "bump",
        "bumpThrough",
    ];
    for fixture in ["compound-place-once", "compound-place-operators"] {
        let input = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../tests/e2e/{fixture}/main.sol"));
        let source = fs::read_to_string(&input).unwrap();
        let docs = emit_sail_documents(&input);
        check_sail_documents(&docs);
        let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
        let mut checked = 0;
        for f in doc["functions"].as_array().unwrap() {
            let name = sail::string(&f["name"]);
            let short = name.rsplit('.').next().unwrap_or(name);
            let Some(body) = function_source(&source, short) else {
                continue;
            };
            assert!(f["body"].is_array(), "{name}: {}", f["refused"]);
            let text = f["body"].to_string();
            for effect in EFFECTS {
                assert_eq!(
                    text.matches(&format!("\"main:main.{effect}\"")).count(),
                    calls_in(body, effect),
                    "{name}: calls of {effect}"
                );
            }
            checked += 1;
        }
        assert!(checked >= 10, "{fixture}: {checked} functions checked");
    }
}

/// The braced body of the first function declared as `name` in `source`.
fn function_source<'a>(source: &'a str, name: &str) -> Option<&'a str> {
    let start = source.find(&format!("function {name}("))?;
    let open = start + source[start..].find('{')?;
    let mut depth = 0usize;
    for (offset, c) in source[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&source[open..=open + offset]);
                }
            }
            _ => {}
        }
    }
    None
}

/// How often `body` calls the function `name` by its bare name.
fn calls_in(body: &str, name: &str) -> usize {
    body.match_indices(&format!("{name}("))
        .filter(|(at, _)| {
            !body[..*at].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.')
        })
        .count()
}

#[test]
fn field_ordinals_and_phantom_contract_arguments_have_existing_sail_forms() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/e2e");
    let docs = emit_sail_documents(&root.join("sail-legacy-slot/main.sol"));
    check_sail_documents(&docs);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = doc["functions"].as_array().unwrap();
    let function = |name: &str| {
        functions
            .iter()
            .find(|f| f["name"] == format!("main:main.Bare.{name}"))
            .unwrap()
    };
    assert_eq!(function("x.ref")["body"][0]["value"]["int"], "1");
    assert_eq!(
        function("x.load")["body"][1]["body"][0]["value"]["name"]["opcode"],
        "sload"
    );
    assert_eq!(
        function("x.store")["body"][0]["body"][0]["e"]["name"]["opcode"],
        "sstore"
    );
    let unwrap = &function("box.store")["body"][0]["init"];
    assert_eq!(unwrap["k"], "project");
    assert_eq!(unwrap["ty"], serde_json::json!({"builtin":"word"}));
    let wrap = &function("box.load")["body"][2]["value"];
    assert_eq!(wrap["callee"]["k"], "ctor");
    assert_eq!(wrap["args"][0]["ty"], serde_json::json!({"builtin":"word"}));
    assert_eq!(
        function("constructor")["body"][0]["means"][0]["e"]["callee"]["name"],
        "main:main.Bare.x.store"
    );
    assert!(functions.iter().all(|f| f["body"].is_array()));
    assert!(
        functions
            .iter()
            .all(|f| f["name"] != "main:main.Bare.first.load")
    );

    let docs = emit_sail_documents(&root.join("sail-phantom-contract/main.sol"));
    check_sail_documents(&docs);
    let doc: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    assert_eq!(doc["contracts"][0]["fields"], serde_json::json!([]));
    let functions = doc["functions"].as_array().unwrap();
    assert!(functions.iter().all(|f| f["body"].is_array()));
    let deploy = functions
        .iter()
        .find(|f| f["origin"]["generated"]["kind"] == "ContractDeploymentMain")
        .unwrap();
    let call = &deploy["body"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["name"] == "conargs")
        .unwrap()["init"]["callee"];
    assert_eq!(call["tyArgs"], serde_json::json!([{"var":0}]));
    let label = &functions[0]["body"][0]["arms"][0]["pats"][0];
    assert_eq!(
        label,
        &serde_json::json!({"k":"lit","int":"1","ty":{"builtin":"word"}})
    );
}

#[test]
fn a_contracts_data_types_take_the_contracts_arguments_first() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(t) }
    enum Chain { End, Next(Holder<Chain>) }
    function make(x: t) returns (Holder<word>) { return Holder.Hold(x); }
    function twice(x: t) returns (Holder<word>) { return make(x); }
    function fromWord(x: word) { let value = make(x); }
    function isEnd(x: Chain) returns (word) {
        match (x) {
            case .End { return 1; }
            case .Next(tail) { return 0; }
        }
    }
    function main() {}
}
contract Both<t, u> {
    struct Holder<a> { first: t; second: u; value: a; }
    type Example(a) = Holder<a>;
    function first<a>(x: Example<a>) returns (t) { return x.first; }
    function main() {}
}
contract Plain {
    enum Holder<a> { Hold(a) }
    function make(x: word) returns (Holder<word>) { return Holder.Hold(x); }
    function main() {}
}
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let t = serde_json::json!({"var": 0});
    let word = serde_json::json!({"builtin": "word"});
    let holder = serde_json::json!({"adt": "main:main.C.Holder", "args": [t, word]});
    let chain = serde_json::json!({"adt": "main:main.C.Chain", "args": [t]});
    let nested = serde_json::json!({"adt": "main:main.C.Holder", "args": [t, chain]});
    let adts = &main["adts"];
    assert_eq!(adts[0]["typeParams"], serde_json::json!(["t", "a"]));
    assert_eq!(adts[0]["ctors"][0]["fields"], serde_json::json!([t]));
    assert_eq!(adts[1]["typeParams"], serde_json::json!(["t"]));
    assert_eq!(adts[1]["ctors"][1]["fields"][0], nested);

    for name in ["main:main.C.make", "main:main.C.twice"] {
        let function = sail_function(&main, name);
        assert_eq!(function["ret"], holder);
        let call = &function["body"][0]["value"];
        assert_eq!(call["ty"], holder);
        assert_eq!(call["callee"]["ty"]["fn"]["ret"], holder);
    }
    let twice = sail_function(&main, "main:main.C.twice");
    assert_eq!(
        twice["body"][0]["value"]["callee"]["tyArgs"],
        serde_json::json!([t])
    );
    let from_word = sail_function(&main, "main:main.C.fromWord");
    let callee = &from_word["body"][0]["init"]["callee"];
    assert_eq!(callee["tyArgs"], serde_json::json!([word]));
    assert_eq!(
        callee["ty"]["fn"]["ret"]["args"],
        serde_json::json!([word, word])
    );
    let is_end = sail_function(&main, "main:main.C.isEnd");
    assert_eq!(is_end["params"][0]["ty"], chain);
    let next = &is_end["body"][0]["arms"][1]["pats"][0];
    assert_eq!(next["ty"], chain);
    assert_eq!(next["args"][0]["ty"], nested);

    let vars = serde_json::json!([t, {"var": 1}, {"var": 2}]);
    assert_eq!(adts[2]["typeParams"], serde_json::json!(["t", "u", "a"]));
    assert_eq!(adts[2]["ctors"][0]["fields"], vars);
    let first = sail_function(&main, "main:main.Both.first");
    assert_eq!(
        first["params"][0]["ty"],
        serde_json::json!({"adt": "main:main.Both.Holder", "args": vars})
    );
    assert_eq!(first["body"][0]["value"]["ty"], t);
    let plain = sail_function(&main, "main:main.Plain.make");
    assert_eq!(
        plain["ret"],
        serde_json::json!({"adt": "main:main.Plain.Holder", "args": [word]})
    );
}

#[test]
fn a_local_data_type_makes_a_generic_contracts_layout_open() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
contract C<t> {
    enum Box { Box(word) }
    x: Box;
    function get() returns (Box) { return x; }
    function main() {}
}
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let contract = &main["contracts"][0];
    let reason = "a field of a contract with type parameters";
    assert_eq!(contract["refused"], reason);
    assert!(contract.get("fields").is_none());
    assert!(contract.get("typeParams").is_none());
    assert_eq!(sail_function(&main, "main:main.C.get")["refused"], reason);
    assert!(
        main["functions"]
            .as_array()
            .unwrap()
            .iter()
            .all(|f| !sail::string(&f["name"]).starts_with("main:main.C.x."))
    );
}

#[test]
fn a_local_mapping_key_in_a_generic_contract_prevents_later_field_offsets() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
import * from std;
contract C<t> {
    enum Key { Key(word) }
    xs: mapping(Key => word);
    z: word;
    function get() returns (word) { return z; }
    function main() {}
}
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let reason = "a field of a contract with type parameters";
    assert_eq!(main["contracts"][0]["refused"], reason);
    assert_eq!(sail_function(&main, "main:main.C.get")["refused"], reason);
    assert!(
        main["functions"]
            .as_array()
            .unwrap()
            .iter()
            .all(|f| f["name"] != "main:main.C.z.ref")
    );
}

#[test]
fn constructor_field_initializers_are_field_writes_in_declaration_scope() {
    let input = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/e2e/contract-field-initializer-constructor/main.sol");
    let docs = emit_sail_documents(&input);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let constructor = &main["contracts"][0]["constructor"];
    let init = main["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| &f["name"] == constructor)
        .unwrap();
    assert_eq!(
        init["origin"],
        serde_json::json!({"source": {"module": ["main"]}})
    );
    let body = init["body"].as_array().unwrap();
    let writers = [
        ("base", "std:std.impl#CanWrite<storage(uint256),uint256>"),
        (
            "previous",
            "std:std.impl#CanWrite<storage(uint256),uint256>",
        ),
        (
            "overwritten",
            "std:std.impl#CanWrite<storage(uint256),uint256>",
        ),
        ("raw", "std:std.impl#CanWrite<storage(word),word>"),
        ("narrow", "std:unsigned.impl#CanWrite<storage(uint8),uint8>"),
        ("flag", "std:std.impl#CanWrite<storage(bool),bool>"),
        ("owner", "std:std.impl#CanWrite<storage(address),address>"),
        ("point", "main:main.Point.impl#CanWrite"),
    ];
    let (initializers, user_body) = body.split_at(writers.len());
    let written = &user_body[0];
    assert_eq!(written["form"]["fieldWrite"], "saved");
    assert!(written.get("origin").is_none());
    let assign = &written["means"][0]["e"]["callee"];
    assert_eq!(assign["trait"], "std:std.Assign");
    assert_eq!(assign["method"], "assign");
    for (stmt, (name, writer)) in initializers.iter().zip(writers) {
        let field = format!("main:main.C.{name}");
        assert_eq!(stmt["form"]["fieldWrite"], name);
        assert_eq!(
            stmt["origin"]["generated"],
            serde_json::json!({
                "kind": "ContractFieldInitializer", "from": field,
            })
        );
        let call = &stmt["means"][0]["e"];
        let callee = &call["callee"];
        assert_eq!(callee["trait"], assign["trait"]);
        assert_eq!(callee["method"], assign["method"]);
        let evidence = &callee["evidence"];
        assert_eq!(evidence["impl"], "std:std.impl#Assign<$0,$1>");
        let [sub] = evidence["sub"].as_array().unwrap().as_slice() else {
            panic!("expected one writer for {field}");
        };
        assert_eq!(sub["impl"], writer);
        assert_eq!(call["args"][0]["callee"]["name"], format!("{field}.ref"));
    }
    for stmt in &initializers[..3] {
        assert_eq!(&stmt["means"][0]["e"]["callee"], assign);
    }
    assert_eq!(
        body[1]["means"][0]["e"]["args"][1]["form"]["fieldRead"],
        "base"
    );
    assert_eq!(
        body[2]["means"][0]["e"]["args"][1]["callee"]["name"],
        "main:main.seed"
    );
    assert_eq!(user_body[1]["k"], "match");
}

#[test]
fn imported_tuple_result_alias_has_a_complete_adapter_and_runtime() {
    let input = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/e2e/abi-tuple-imported-alias/main.sol");
    let docs = emit_sail_documents(&input);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = main["functions"].as_array().unwrap();
    let [.., adapter, runtime] = functions.as_slice() else {
        panic!("missing dispatch functions");
    };
    assert_eq!(adapter["name"], "main:main.C.$solcore$dispatch$adapter$a");
    assert_eq!(
        adapter["origin"]["generated"],
        serde_json::json!({"kind": "ContractDispatchAdapter", "from": "main:main.C"})
    );
    assert!(adapter["body"].is_array());
    assert!(runtime["body"].is_array());
    let contract = &main["contracts"][0];
    assert_eq!(contract["methods"][0]["function"], "main:main.C.a");
    assert_eq!(contract["runtime"], runtime["name"]);
}

#[test]
fn returning_fixture_names_its_payable_fallback() {
    let input =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sail/returning/main.sol");
    let docs = emit_sail_documents(&input);
    let text = &docs["main.sail.json"];
    let main: Value = serde_json::from_str(text).unwrap();
    assert_eq!(
        main["contracts"][0]["fallback"],
        serde_json::json!({"function": "main:main.Returning.fallback", "payable": true}),
    );
    assert_eq!(text, include_str!("fixtures/sail/returning/main.sail.json"));
}

#[test]
fn nonpayable_and_default_fallbacks_are_distinct() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("main.sol");
    fs::write(
        &input,
        "pragma solcore;
import * from std;
import * from std.dispatch;
contract Declared { fallback() {} }
contract Defaulted {}
",
    )
    .unwrap();
    let docs = emit_sail_documents(&input);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let contracts = main["contracts"].as_array().unwrap();
    let contract = |name| contracts.iter().find(|c| c["name"] == name).unwrap();
    assert_eq!(
        contract("main:main.Declared")["fallback"],
        serde_json::json!({"function": "main:main.Declared.fallback", "payable": false}),
    );
    assert!(contract("main:main.Defaulted").get("fallback").is_none());
}

#[test]
fn derived_generic_is_an_ordinary_impl_in_the_adts_library() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
import { Choice, Rep } from @shapes.types;
import * from std.Generic;
function convert<a>(x: Choice<a>) returns (Rep<a>) { return Generic.from(x); }
function concrete(x: Rep<word>) returns (Choice<word>) { return Generic.to(x); }
"#,
    )
    .unwrap();
    let library = concat!(
        "shapes=",
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/sail/generic"
    );
    let docs = emit_sail_with_args(&entry, &["--lib", library]);
    check_sail_documents(&docs);
    let shapes: Value = serde_json::from_str(&docs["shapes.sail.json"]).unwrap();
    let impls = shapes["impls"].as_array().unwrap();
    // The other ADTs have zero constructors or an explicit opt-out.
    assert_eq!(impls.len(), 1);
    let instance = &impls[0];
    assert_eq!(instance["name"], "shapes:types.Choice.impl#Generic");
    assert_eq!(instance["typeParams"], serde_json::json!(["a"]));
    assert_eq!(instance["head"]["trait"], "std:Generic.Generic");
    assert_eq!(instance["default"], false);
    assert_eq!(instance["preds"], serde_json::json!([]));
    assert_eq!(instance["methods"].as_array().unwrap().len(), 2);
    let functions = shapes["functions"].as_array().unwrap();
    for (i, method, reference) in [(0, "from", "referenceFrom"), (1, "to", "referenceTo")] {
        let slot = &instance["methods"][i];
        assert_eq!(slot["method"], method);
        let generated = functions
            .iter()
            .find(|f| f["name"] == slot["function"])
            .unwrap();
        let source = functions
            .iter()
            .find(|f| f["name"] == format!("shapes:types.{reference}"))
            .unwrap();
        assert!(source["body"].is_array());
        for key in ["typeParams", "preds", "params", "ret", "body"] {
            assert_eq!(generated[key], source[key], "{method} {key}");
        }
    }
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    assert_eq!(main["impls"], serde_json::json!([]));
    for (name, ty) in [
        ("convert", serde_json::json!({"var": 0})),
        ("concrete", serde_json::json!({"builtin": "word"})),
    ] {
        let caller = main["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["name"] == format!("main:main.{name}"))
            .unwrap();
        assert_eq!(
            caller["body"][0]["value"]["callee"]["evidence"],
            serde_json::json!({"impl": instance["name"], "tyArgs": [ty], "sub": []})
        );
    }
}

#[test]
fn renamed_generic_respects_the_pragma_and_an_own_abi_marker_enables_no_codecs() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
pragma no-generic-instance-for Manual;
import * from std;
import * from std.dispatch;
import { Generic as G } from std.Generic;

trait ABIDeriving<t> {}
enum Pair { Pair(word, word) }
enum Manual { Manual(word) }
impl G<Manual, word> {
    function from(x: Manual) returns (word) { return 7; }
    function to(x: word) returns (Manual) { return Manual(x); }
}
function convert(x: Pair) returns (pair<word, word>) { return G.from(x); }
function manual(x: Manual) returns (word) { return G.from(x); }
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    assert_eq!(main["impls"].as_array().unwrap().len(), 2);
    for (caller, instance) in [
        ("convert", "main:main.Pair.impl#Generic"),
        ("manual", "main:main.impl#Generic<Manual,word>"),
    ] {
        assert_eq!(
            sail_impl(&main, instance)["head"]["trait"],
            "std:Generic.Generic"
        );
        assert_eq!(
            sail_function(&main, &format!("main:main.{caller}"))["body"][0]["value"]["callee"]["evidence"]
                ["impl"],
            instance
        );
    }
}

#[test]
fn derived_codecs_use_std_definitions_even_with_local_namesakes() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
import { uint256, ABIEncode as Enc, ABIAttribs as Attr, ABIDecode as Dec,
         ABIDecoder as Decoder, WordReader as Reader } from std;
import { SigString as Tags } from std.dispatch;
import { Generic as G } from std.Generic;
import { ABIDeriving as Codecs } from std.ABIGeneric;

trait Generic<a, rep> {}
trait ABIDeriving<t> {}
trait ABIAttribs<t> {}
trait ABIDecode<d, t> {}
trait WordReader<t> {}
type ABIDecoder = word;
enum Choice { First(uint256), Second(uint256) }
function main() returns (word) {
    return Enc.encodeInto(Choice.Second(uint256(7)), 128, 0, 192);
}
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    for (family, class) in [
        ("Generic", "std:Generic.Generic"),
        ("AbiAttribs", "std:std.ABIAttribs"),
        ("AbiEncode", "std:std.ABIEncode"),
        ("AbiDecode", "std:std.ABIDecode"),
    ] {
        let instance = sail_impl(&main, &format!("main:main.Choice.impl#{family}"));
        assert_eq!(instance["head"]["trait"], class);
        for slot in instance["methods"].as_array().unwrap() {
            let method = sail_function(&main, sail::string(&slot["function"]));
            assert!(method["body"].is_array(), "{method:#?}");
        }
    }
    let decode = sail_impl(&main, "main:main.Choice.impl#AbiDecode");
    assert_eq!(decode["preds"][0]["trait"], "std:std.WordReader");
    assert_eq!(decode["head"]["main"]["adt"], "std:std.ABIDecoder");
    assert_eq!(
        sail_function(&main, "main:main.main")["body"][0]["value"]["callee"]["evidence"]["impl"],
        "main:main.Choice.impl#AbiEncode"
    );
}

/// A program's own trait named `Generic` is an ordinary trait. The compiler derives no instance of
/// it, so the impl the program writes is the one impl of its document and the evidence of its call.
#[test]
fn an_own_generic_trait_has_only_its_written_impls() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
trait Generic<a, rep> {
    function from(x: a) returns (rep);
    function to(x: rep) returns (a);
}
enum Pair { Pair(word, word) }
impl Generic<Pair, word> {
    function from(x: Pair) returns (word) { return 7; }
    function to(x: word) returns (Pair) { return Pair(x, x); }
}
function convert(x: Pair) returns (word) { return Generic.from(x); }
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let impls = main["impls"].as_array().unwrap();
    assert_eq!(impls.len(), 1, "{impls:#?}");
    let written = sail_impl(&main, "main:main.impl#Generic<Pair,word>");
    assert_eq!(written["head"]["trait"], "main:main.Generic");
    assert_eq!(written["default"], false);
    for method in ["from", "to"] {
        assert!(
            sail_function(
                &main,
                &format!("main:main.impl#Generic<Pair,word>.{method}")
            )["body"]
                .is_array()
        );
    }
    assert_eq!(
        sail_function(&main, "main:main.convert")["body"][0]["value"]["callee"]["evidence"],
        serde_json::json!({"impl": "main:main.impl#Generic<Pair,word>", "tyArgs": [], "sub": []})
    );
}

#[test]
fn derived_storage_of_a_struct_field_is_written_as_impls_with_bodies() {
    let (docs, main) = derived_storage_documents(
        "struct Point {
    x: uint256;
    y: address;
}
contract C {
    point: Point;
    count: uint256;
    function setPoint(x: uint256, y: address) public {
        point = Point(x, y);
    }
    function getX() public returns (uint256) {
        match (point) {
            case Point(x, _) {
                return x;
            }
        }
    }
    function getCount() public returns (uint256) {
        return count;
    }
}",
    );
    let point = serde_json::json!({"adt": "main:main.Point", "args": []});
    let rep = serde_json::json!({"pair": [
        {"adt": "std:std.uint256", "args": []}, {"adt": "std:std.address", "args": []}
    ]});
    check_derived_storage_impls(&main, "main:main.Point", &[], &point, &rep);
    assert_eq!(docs.len(), 2);

    // Each use names the ADT's impls, and no proof is left as `derived`.
    let uses = |function: &str| impls_in(sail_function(&main, function));
    let size =
        serde_json::json!({"impl": "main:main.Point.impl#StorageSize", "tyArgs": [], "sub": []});
    assert!(evidence_in(sail_function(&main, "main:main.C.count.ref")).contains(&size));
    assert!(uses("main:main.C.setPoint").contains("main:main.Point.impl#CanWrite"));
    assert!(uses("main:main.C.getX").contains("main:main.Point.impl#CanStore"));
}

#[test]
fn derived_storage_checks_each_operation_on_the_representation() {
    let (_, main) = derived_storage_documents(
        "enum Outer { Outer(Table) }
enum Table { Table(mapping(uint256 => uint256)) }
enum Buffer { Buffer(uint256[]) }
enum Pair<a> { Pair(a, Table) }
enum Container<a> { Container(Box<a>) }
enum Box<a> { Box(a) }

pragma no-generic-instance-for Leaf;
enum Leaf { Leaf(word) }
impl StorageSize<Leaf> {
    function size(p: Proxy<Leaf>) returns (word) { return 1; }
}
impl CanStore<storage<Leaf>, Leaf> {
    function load(p: storage<Leaf>) returns (Leaf) { return Leaf(0); }
    function store(p: storage<Leaf>, v: Leaf) where storage<Leaf>: CanWrite<Leaf> {
        CanWrite.write(p, v);
    }
}
enum Readable { Readable(Leaf) }
enum Writable { Writable(Choice) }
enum Choice { Choice(word) }
impl CanStore<storage<Choice>, Choice> {
    function load(p: storage<Choice>) returns (Choice) { return Choice(0); }
    function store(p: storage<Choice>, v: Choice) where storage<Choice>: CanWrite<Choice> {
        CanWrite.write(p, v);
    }
}",
    );
    for ty in ["Outer", "Table", "Buffer", "Pair"] {
        let prefix = format!("main:main.{ty}.impl#");
        for name in ["Generic", "StorageSize"] {
            sail_impl(&main, &format!("{prefix}{name}"));
        }
        for section in ["impls", "functions"] {
            for item in main[section].as_array().unwrap() {
                let name = sail::string(&item["name"]);
                assert!(!name.starts_with(&format!("{prefix}Can")), "{name}");
            }
        }
    }
    for ty in ["Container", "Box"] {
        for method in ["CanStore.load", "CanStore.store", "CanWrite.write"] {
            let name = format!("main:main.{ty}.impl#{method}");
            assert!(sail_function(&main, &name)["body"].is_array(), "{name}");
        }
    }
    // Readable has only a reader. Choice's competing readers leave
    // Writable with only a writer.
    for (ty, present, absent) in [
        ("Readable", "CanStore", "CanWrite"),
        ("Writable", "CanWrite", "CanStore"),
    ] {
        let prefix = format!("main:main.{ty}.impl#");
        let implementation = sail_impl(&main, &format!("{prefix}{present}"));
        for slot in implementation["methods"].as_array().unwrap() {
            assert!(sail_function(&main, sail::string(&slot["function"]))["body"].is_array());
        }
        for section in ["impls", "functions"] {
            assert!(!main[section].as_array().unwrap().iter().any(|item| {
                sail::string(&item["name"]).starts_with(&format!("{prefix}{absent}"))
            }));
        }
    }
    let store = sail_function(&main, "main:main.Readable.impl#CanStore.store");
    assert_eq!(store["preds"][0]["trait"], "std:std.CanWrite");
    assert_eq!(store["body"][0]["value"]["callee"]["evidence"]["given"], 0);
}

#[test]
fn an_unsupported_reader_method_suppresses_the_whole_reader_impl() {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/sail/derived_storage_methods/main.sol");
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    sail_impl(&main, "main:main.Box.impl#StorageSize");
    assert!(sail_function(&main, "main:main.Box.impl#CanWrite.write")["body"].is_array());
    for section in ["impls", "functions"] {
        assert!(!main[section].as_array().unwrap().iter().any(|item| {
            sail::string(&item["name"]).starts_with("main:main.Box.impl#CanStore")
        }));
    }
}

#[test]
fn derived_store_without_a_writer_premise_delegates_to_the_representation() {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../specialize/tests/fixtures/derived_storage_evidence_replay/main.sol");
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let store = sail_function(&main, "main:types.Box.impl#CanStore.store");
    let call = &store["body"][0]["arms"][0]["body"][0]["value"];
    assert_eq!(call["callee"]["trait"], "main:storage_support.CanStore");
    assert_eq!(call["callee"]["method"], "store");
    assert_eq!(call["callee"]["evidence"]["given"], 0);
    assert_eq!(call["args"][0]["ty"]["args"][0]["var"], 0);
    assert_eq!(call["args"][1]["callee"]["method"], "from");
    assert!(sail_function(&main, "main:types.Box.impl#CanStore.load")["body"].is_array());
}

#[test]
fn derived_storage_of_enum_fields_is_written_as_impls_with_bodies() {
    let (_, main) = derived_storage_documents(
        "enum Switch {
    Off,
    On
}
enum Option<a> {
    None,
    Some(a)
}
contract C {
    state: Switch;
    value: Option<uint256>;
    function flip() public {
        match (state) {
            case Switch.Off {
                state = Switch.On;
            }
            case Switch.On {
                state = Switch.Off;
            }
        }
    }
    function set(v: uint256) public {
        value = Option.Some(v);
    }
    function isSome() public returns (bool) {
        match (value) {
            case Option.None {
                return false;
            }
            case Option.Some(_) {
                return true;
            }
        }
    }
}",
    );
    let unit = serde_json::json!({"builtin": "unit"});
    let switch = serde_json::json!({"adt": "main:main.Switch", "args": []});
    let rep = serde_json::json!({"sum": [unit, unit]});
    check_derived_storage_impls(&main, "main:main.Switch", &[], &switch, &rep);
    let option = serde_json::json!({"adt": "main:main.Option", "args": [{"var": 0}]});
    let rep = serde_json::json!({"sum": [unit, {"var": 0}]});
    check_derived_storage_impls(&main, "main:main.Option", &["a"], &option, &rep);

    // A generic ADT's impl takes its parameters' storage impls as premises.
    let uint256 = serde_json::json!({"adt": "std:std.uint256", "args": []});
    let handle = |ty: &Value| serde_json::json!({"adt": "std:std.storage", "args": [ty]});
    let premise = |class: &str, main: Value, args: Vec<Value>| serde_json::json!({"trait": format!("std:std.{class}"), "main": main, "args": args});
    let size = premise("StorageSize", serde_json::json!({"var": 0}), vec![]);
    for class in ["CanStore", "CanWrite"] {
        let implementation = sail_impl(&main, &format!("main:main.Option.impl#{class}"));
        let var = serde_json::json!({"var": 0});
        assert_eq!(
            implementation["preds"],
            serde_json::json!([premise(class, handle(&var), vec![var.clone()]), size])
        );
    }
    let writes = evidence_in(sail_function(&main, "main:main.C.set"));
    assert!(writes.contains(&serde_json::json!({
        "impl": "main:main.Option.impl#CanWrite",
        "tyArgs": [uint256],
        "sub": [
            {"impl": "std:std.impl#CanWrite<storage(uint256),uint256>", "tyArgs": [], "sub": []},
            {"impl": "std:std.impl#StorageSize<uint256>", "tyArgs": [], "sub": []}
        ]
    })));
    // Inside, the parameter's reader is the impl's first premise.
    let load = sail_function(&main, "main:main.Option.impl#CanStore.load");
    let reader = &load["body"][0]["arms"][0]["body"][0]["value"]["args"][0]["callee"]["evidence"];
    assert_eq!(
        reader["impl"],
        "std:StorageGeneric.impl#CanStore<storage(sum($0,$1)),sum($0,$1)>"
    );
    assert_eq!(reader["sub"][1], serde_json::json!({"given": 0}));
    let uses = |function: &str| impls_in(sail_function(&main, function));
    for function in ["main:main.C.flip", "main:main.C.isSome"] {
        assert!(
            uses(function)
                .iter()
                .any(|name| name.starts_with("main:main.") && name.contains(".impl#CanStore"))
        );
    }
    assert!(uses("main:main.C.flip").contains("main:main.Switch.impl#CanWrite"));
}

/// A module importing `std.StorageGeneric` around `body`, and its main document.
fn derived_storage_documents(body: &str) -> (BTreeMap<String, String>, Value) {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        format!(
            "pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
{body}
"
        ),
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    for (file, text) in &docs {
        assert!(
            !text.contains(r#""derived""#),
            "{file} has derived evidence"
        );
    }
    let main = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    (docs, main)
}

/// The three derived storage impls of `adt`, each a generated impl whose
/// methods have the specializer's delegations through `rep` as bodies.
fn check_derived_storage_impls(main: &Value, adt: &str, params: &[&str], ty: &Value, rep: &Value) {
    let generic = serde_json::json!({
        "impl": format!("{adt}.impl#Generic"),
        "tyArgs": (0..params.len()).map(|i| serde_json::json!({"var": i})).collect::<Vec<_>>(),
        "sub": [],
    });
    let handle = |ty: &Value| serde_json::json!({"adt": "std:std.storage", "args": [ty]});
    let fn_ty = |params: Vec<&Value>, ret: &Value| serde_json::json!({"fn": {"params": params, "ret": ret}});
    let word = serde_json::json!({"builtin": "word"});
    let unit = serde_json::json!({"builtin": "unit"});
    for (class, methods) in [
        ("StorageSize", &["size"][..]),
        ("CanStore", &["store", "load"]),
        ("CanWrite", &["write"]),
    ] {
        let name = format!("{adt}.impl#{class}");
        let implementation = sail_impl(main, &name);
        assert_eq!(implementation["typeParams"], serde_json::json!(params));
        assert_eq!(
            implementation["origin"],
            serde_json::json!({"generated": {"kind": format!("Derived{class}"), "from": adt}})
        );
        let (subject, args) = if class == "StorageSize" {
            (ty.clone(), vec![])
        } else {
            (handle(ty), vec![ty.clone()])
        };
        assert_eq!(
            implementation["head"],
            serde_json::json!({"trait": format!("std:std.{class}"), "main": subject, "args": args})
        );
        assert_eq!(implementation["supers"], serde_json::json!([]));
        assert_eq!(implementation["default"], false);
        let slots = implementation["methods"].as_array().unwrap();
        assert_eq!(slots.len(), methods.len());
        for (slot, method) in slots.iter().zip(methods) {
            let function = format!("{name}.{method}");
            assert_eq!(slot["method"], *method);
            assert_eq!(slot["function"], function);
            let function = sail_function(main, &function);
            assert_eq!(function["origin"], implementation["origin"]);
            assert_eq!(function["typeParams"], implementation["typeParams"]);
            let body = function["body"]
                .as_array()
                .unwrap_or_else(|| panic!("{}", function["refused"]));
            let result = if *method == "size" || *method == "store" {
                &body[0]["value"]
            } else {
                // The handle changes from storage<T> to storage<rep> at its slot.
                let arm = &body[0]["arms"][0];
                assert_eq!(body[0]["scrutinees"][0]["k"], "param");
                assert_eq!(arm["pats"][0]["adt"], "std:std.storage");
                assert_eq!(arm["pats"][0]["args"][0]["k"], "var");
                &arm["body"][0]["value"]
            };
            let callee = &result["callee"];
            let rep_slot = serde_json::json!({
                "k": "call",
                "callee": {"k": "ctor", "adt": "std:std.storage", "index": 0, "name": "storage",
                           "ty": fn_ty(vec![&word], &handle(rep))},
                "args": [{"k": "local", "local": 0, "name": "slot", "ty": word}],
                "ty": handle(rep),
            });
            match *method {
                "size" => {
                    assert_eq!(callee["method"], "size");
                    assert_eq!(result["args"][0]["ty"]["args"][0], *rep);
                }
                "store" => {
                    // The caller's writer, as the specializer forwards it.
                    assert_eq!(callee["trait"], "std:std.CanWrite");
                    assert_eq!(
                        callee["evidence"],
                        serde_json::json!({"given": function["preds"].as_array().unwrap().len() - 1})
                    );
                }
                "load" => {
                    assert_eq!(callee["trait"], "std:Generic.Generic");
                    assert_eq!(callee["method"], "to");
                    assert_eq!(callee["evidence"], generic);
                    let loaded = &result["args"][0];
                    assert_eq!(loaded["callee"]["method"], "load");
                    assert_eq!(loaded["callee"]["ty"], fn_ty(vec![&handle(rep)], rep));
                    assert_eq!(loaded["args"][0], rep_slot);
                }
                "write" => {
                    assert_eq!(callee["trait"], "std:std.CanWrite");
                    assert_eq!(callee["ty"], fn_ty(vec![&handle(rep), rep], &unit));
                    assert_eq!(result["args"][0], rep_slot);
                    let from = &result["args"][1];
                    assert_eq!(from["callee"]["method"], "from");
                    assert_eq!(from["callee"]["evidence"], generic);
                    assert_eq!(from["args"][0]["k"], "param");
                }
                _ => unreachable!(),
            }
        }
    }
}

fn sail_impl<'a>(doc: &'a Value, name: &str) -> &'a Value {
    doc["impls"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == name)
        .unwrap_or_else(|| panic!("no impl {name}"))
}

fn sail_function<'a>(doc: &'a Value, name: &str) -> &'a Value {
    doc["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// Every evidence object in `value` that names an impl.
fn evidence_in(value: &Value) -> Vec<Value> {
    let mut found = Vec::new();
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::Object(object) => {
                if object.contains_key("impl") {
                    found.push(value.clone());
                }
                pending.extend(object.values());
            }
            Value::Array(items) => pending.extend(items),
            _ => {}
        }
    }
    found
}

fn impls_in(value: &Value) -> std::collections::BTreeSet<String> {
    evidence_in(value)
        .iter()
        .map(|evidence| sail::string(&evidence["impl"]).to_owned())
        .collect()
}

#[test]
fn method_fields_evidence_retains_declared_arity_across_modules() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("types.sol"),
        "pragma solcore;
import * from std;
import * from std.Generic;
import * from std.ABIGeneric;
export { Choice };
type U = ();
enum Choice { Empty, Present(U) }",
    )
    .unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
import { Choice } from types;
function spelling() returns (string) { return MethodFields.methodFields(@Choice); }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let spelling = main["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["name"] == "main:main.spelling")
        .unwrap();
    // The compiler's derived `MethodFields<Choice>` is the generated impl
    // `Choice.impl#MethodFields`, whose one assumption is `MethodFields` of
    // Choice's field shape and whose `methodFields` spells that shape.
    let evidence = &spelling["body"][0]["value"]["callee"]["evidence"];
    assert_eq!(evidence["impl"], "main:types.Choice.impl#MethodFields");
    assert_eq!(evidence["tyArgs"], serde_json::json!([]));
    let derived = sail_impl(&main, "main:types.Choice.impl#MethodFields");
    assert_eq!(
        derived["head"],
        serde_json::json!({
            "trait":"std:dispatch.MethodFields", "main":{"adt":"main:types.Choice","args":[]}, "args":[]
        })
    );
    assert_eq!(
        derived["origin"]["generated"],
        serde_json::json!({"kind": "DerivedMethodFields", "from": "main:types.Choice"})
    );
    let method = sail_function(&main, "main:types.Choice.impl#MethodFields.methodFields");
    let delegated = &method["body"][0]["value"];
    assert_eq!(delegated["callee"]["method"], "methodFields");
    assert_eq!(
        delegated["callee"]["evidence"],
        serde_json::json!({"given": 0})
    );
    assert_eq!(
        derived["preds"][0]["main"],
        delegated["args"][0]["ty"]["args"][0]
    );
    check_sail_documents(&docs);
    let shape = &evidence["sub"][0];
    assert_eq!(shape["impl"], "std:dispatch.impl#MethodFields<sum($0,$1)>");
    assert_eq!(
        shape["tyArgs"],
        serde_json::json!([
            {"builtin":"unit"}, {"adt":"std:dispatch.TupleValue","args":[{"builtin":"unit"}]}
        ])
    );
}

#[test]
fn derived_abi_codecs_of_a_one_constructor_adt_are_generated_impls() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.Generic;
import * from std.ABIGeneric;
type U = ();
enum Row { Row(uint256, U) }
function size() returns (word) { return ABIAttribs.headSize(@Row); }
function read(d: ABIDecoder<Row, CalldataWordReader>) returns (Row) { return ABIDecode.decode(d, 0); }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    // The compiler's derived `ABIAttribs<Row>` and `ABIDecode<ABIDecoder<Row, r>, Row>`
    // are generated impls; a body's evidence names them, with the reader as the
    // decoder impl's last type argument.
    let size = sail_function(&main, "main:main.size");
    assert_eq!(
        size["body"][0]["value"]["callee"]["evidence"],
        serde_json::json!({"impl": "main:main.Row.impl#AbiAttribs", "tyArgs": [], "sub": []})
    );
    let read = sail_function(&main, "main:main.read");
    let evidence = &read["body"][0]["value"]["callee"]["evidence"];
    assert_eq!(evidence["impl"], "main:main.Row.impl#AbiDecode");
    assert_eq!(
        evidence["tyArgs"],
        serde_json::json!([{"adt": "std:std.CalldataWordReader", "args": []}])
    );
    let attribs = sail_impl(&main, "main:main.Row.impl#AbiAttribs");
    assert_eq!(
        attribs["origin"]["generated"],
        serde_json::json!({"kind": "DerivedAbiAttribs", "from": "main:main.Row"})
    );
    let decode = sail_impl(&main, "main:main.Row.impl#AbiDecode");
    assert_eq!(decode["typeParams"], serde_json::json!(["reader"]));
    assert_eq!(decode["preds"][0]["trait"], "std:std.WordReader");
    // headSize and isStatic are the ABI tuple's of the representation, `(uint256, ())`.
    let rep =
        serde_json::json!({"pair": [{"adt": "std:std.uint256", "args": []}, {"builtin": "unit"}]});
    let tuple = serde_json::json!({"adt": "std:std.ABITuple", "args": [rep]});
    for method in ["headSize", "isStatic"] {
        let body =
            &sail_function(&main, &format!("main:main.Row.impl#AbiAttribs.{method}"))["body"];
        let delegated = &body[0]["value"];
        assert_eq!(delegated["callee"]["method"], method);
        assert_eq!(delegated["args"][0]["ty"]["args"][0], tuple);
    }
    // encodeInto encodes the ABI tuple of `Generic.from` of the value.
    let encode = sail_impl(&main, "main:main.Row.impl#AbiEncode");
    assert_eq!(
        encode["origin"]["generated"],
        serde_json::json!({"kind": "DerivedAbiEncode", "from": "main:main.Row"})
    );
    let body = &sail_function(&main, "main:main.Row.impl#AbiEncode.encodeInto")["body"];
    let delegated = &body[0]["value"];
    assert_eq!(delegated["callee"]["method"], "encodeInto");
    let framed = &delegated["args"][0];
    assert_eq!(framed["ty"], tuple);
    assert_eq!(framed["callee"]["name"], "ABITuple");
    assert_eq!(framed["args"][0]["callee"]["method"], "from");
    // decode is Generic.to of the representation's decode at the same reader.
    let body = &sail_function(&main, "main:main.Row.impl#AbiDecode.decode")["body"];
    let arm = &body[0]["arms"][0];
    assert_eq!(arm["pats"][0]["name"], "ABIDecoder");
    let to = &arm["body"][0]["value"];
    assert_eq!(to["callee"]["trait"], "std:Generic.Generic");
    assert_eq!(to["callee"]["method"], "to");
    let inner = &to["args"][0];
    assert_eq!(inner["callee"]["method"], "decode");
    assert_eq!(inner["args"][0]["callee"]["name"], "ABIDecoder");
    assert_eq!(inner["args"][1]["k"], "param");
    check_sail_documents(&docs);
}

#[test]
fn derived_abi_attribs_of_a_sum_are_the_variant_codecs() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;
enum Choice { Small(uint256), Blob(memory<bytes>) }
function size() returns (word) { return ABIAttribs.headSize(@Choice); }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let size = sail_function(&main, "main:main.size");
    assert_eq!(
        size["body"][0]["value"]["callee"]["evidence"],
        serde_json::json!({"impl": "main:main.Choice.impl#AbiAttribs", "tyArgs": [], "sub": []})
    );
    // isStatic is `and` of the payloads' isStatic, in constructor order.
    let is_static = &sail_function(&main, "main:main.Choice.impl#AbiAttribs.isStatic")["body"][0];
    let and = &is_static["value"];
    assert_eq!(and["callee"]["name"], "std:std.and");
    let payload = |call: &Value| call["args"][0]["ty"]["args"][0].clone();
    assert_eq!(
        payload(&and["args"][0]),
        serde_json::json!({"adt": "std:std.uint256", "args": []})
    );
    assert_eq!(
        payload(&and["args"][1]),
        serde_json::json!({"adt": "std:std.memory", "args": [{"adt": "std:std.bytes", "args": []}]})
    );
    // headSize is 32 + the widest payload head when static, else 32.
    let head = &sail_function(&main, "main:main.Choice.impl#AbiAttribs.headSize")["body"][0];
    assert_eq!(head["k"], "if");
    assert_eq!(head["cond"], *and);
    let inner = &head["then"][0]["value"];
    assert_eq!(inner["callee"]["trait"], "std:std.Add");
    assert_eq!(inner["args"][0]["int"], "32");
    assert_eq!(inner["args"][1]["callee"]["name"], "std:std.maxWord");
    assert_eq!(head["else"][0]["value"]["int"], "32");
    check_sail_documents(&docs);
}

#[test]
fn derived_abi_encode_of_a_sum_frames_each_constructor_with_its_tag() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;
enum Choice { Small(uint256), Pair(uint256, bool) }
function enc(c: Choice, p: word) returns (word) { return ABIEncode.encodeInto(c, p, 0, p); }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let enc = sail_function(&main, "main:main.enc");
    assert_eq!(
        enc["body"][0]["value"]["callee"]["evidence"],
        serde_json::json!({"impl": "main:main.Choice.impl#AbiEncode", "tyArgs": [], "sub": []})
    );
    let encode = sail_impl(&main, "main:main.Choice.impl#AbiEncode");
    assert_eq!(
        encode["origin"]["generated"],
        serde_json::json!({"kind": "DerivedAbiEncode", "from": "main:main.Choice"})
    );
    // encodeInto matches the constructor and frames its fields' product with
    // the tag keccakLit("C(" + sigStr(@rep) + ")").
    let body = &sail_function(&main, "main:main.Choice.impl#AbiEncode.encodeInto")["body"][0];
    assert_eq!(body["k"], "match");
    let arms = body["arms"].as_array().unwrap();
    assert_eq!(arms.len(), 2);
    for (arm, ctor, fields) in [(&arms[0], "Small", 1), (&arms[1], "Pair", 2)] {
        assert_eq!(arm["pats"][0]["name"], ctor);
        assert_eq!(arm["pats"][0]["args"].as_array().unwrap().len(), fields);
        let framed = &arm["body"][0]["value"];
        assert_eq!(framed["callee"]["name"], "std:ABIGeneric.encodeVariant");
        let tag = &framed["args"][0];
        assert_eq!(tag["callee"]["name"], "std:std.keccakLit");
        let text = &tag["args"][0];
        assert_eq!(text["args"][1]["value"], ")");
        assert_eq!(text["args"][0]["args"][0]["value"], format!("{ctor}("));
        assert_eq!(text["args"][0]["args"][1]["callee"]["method"], "sigStr");
        // The rest: the payload, isStatic, the inner head and the three words.
        assert_eq!(framed["args"].as_array().unwrap().len(), 7);
        assert_eq!(framed["args"][2]["callee"]["name"], "std:std.and");
        assert_eq!(framed["args"][4]["k"], "param");
    }
    assert_eq!(
        arms[1]["body"][0]["value"]["args"][1]["callee"]["name"],
        "pair"
    );
    check_sail_documents(&docs);
}

#[test]
fn derived_abi_decode_of_a_sum_selects_the_constructor_by_its_tag() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;
enum Choice { Small(uint256), Pair(uint256, bool) }
function read(d: ABIDecoder<Choice, CalldataWordReader>) returns (Choice) { return ABIDecode.decode(d, 0); }
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let read = sail_function(&main, "main:main.read");
    let evidence = &read["body"][0]["value"]["callee"]["evidence"];
    assert_eq!(evidence["impl"], "main:main.Choice.impl#AbiDecode");
    assert_eq!(
        evidence["tyArgs"],
        serde_json::json!([{"adt": "std:std.CalldataWordReader", "args": []}])
    );
    // decode reads the tag at abiSumReader's reader, then decodes the payload
    // of the constructor whose tag it is at 32, injected into Generic's sum.
    let body = &sail_function(&main, "main:main.Choice.impl#AbiDecode.decode")["body"][0];
    let arm = &body["arms"][0];
    assert_eq!(arm["pats"][0]["name"], "ABIDecoder");
    let stmts = arm["body"].as_array().unwrap();
    assert_eq!(stmts[0]["k"], "let");
    assert_eq!(
        stmts[0]["init"]["callee"]["name"],
        "std:ABIGeneric.abiSumReader"
    );
    assert_eq!(stmts[1]["init"]["callee"]["method"], "read");
    let mut branch = &stmts[2];
    for (ctor, injection) in [("Small", "inl"), ("Pair", "inr")] {
        assert_eq!(branch["k"], "if");
        let tag = &branch["cond"]["args"][1];
        assert_eq!(tag["callee"]["name"], "std:std.keccakLit");
        assert_eq!(
            tag["args"][0]["args"][0]["args"][0]["value"],
            format!("{ctor}(")
        );
        let to = &branch["then"][0]["value"];
        assert_eq!(to["callee"]["method"], "to");
        let injected = &to["args"][0];
        assert_eq!(injected["callee"]["name"], injection);
        let payload = &injected["args"][0];
        assert_eq!(payload["callee"]["method"], "decode");
        assert_eq!(payload["args"][1]["int"], "32");
        branch = &branch["else"][0];
    }
    // Another tag is absurd.
    assert_eq!(branch["value"]["callee"]["name"], "std:std.absurd");
    check_sail_documents(&docs);
}

#[test]
fn std_definitions_and_intrinsic_bodies_are_complete() {
    let doc: Value = serde_json::from_str(include_str!("fixtures/sail/std.sail.json")).unwrap();
    let refused: Vec<_> = ["adts", "traits", "impls", "functions", "contracts"]
        .iter()
        .flat_map(|section| doc[section].as_array().unwrap())
        .filter_map(|def| Some((&def["name"], def.get("refused")?)))
        .collect();
    assert!(refused.is_empty(), "refused std definitions: {refused:?}");

    let mut intrinsics = BTreeMap::new();
    for decl in include_str!("../../../std/std.sol")
        .split("\nfunction ")
        .skip(1)
    {
        let name = decl.split(['(', '<']).next().unwrap();
        if specialize::MonoIntrinsic::from_std_name(name).is_some() {
            let body = decl.split_once('{').unwrap().1.trim_start();
            intrinsics.insert(name, body.starts_with("unimplemented();"));
        }
    }
    assert_eq!(intrinsics.len(), 14);
    assert_eq!(
        intrinsics
            .values()
            .filter(|&&placeholder| placeholder)
            .count(),
        5
    );
    let emitted: BTreeMap<_, _> = doc["functions"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| {
            Some((
                f.get("intrinsic")?.as_str().unwrap(),
                f.get("body").is_none(),
            ))
        })
        .collect();
    assert_eq!(
        emitted, intrinsics,
        "only std's placeholder bodies may be omitted"
    );
}

#[test]
fn generic_struct_fields_and_repeated_superclass_slots() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
import * from std;
struct Record<a> { tag: word; length: a; }
function readLength<a>(x: Record<a>) returns (a) { return x.length; }
function materialize() returns (memory<string>) { return concatLit("a", "b"); }
trait Parent<t> {}
trait Both<a, b> where a: Parent, b: Parent {}
impl<t> Both<t, t> where t: Parent {}
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = main["functions"].as_array().unwrap();
    let function = |name| functions.iter().find(|f| f["name"] == name).unwrap();
    let project = &function("main:main.readLength")["body"][0]["value"];
    assert_eq!(project["k"], "project");
    assert_eq!(project["field"], 1);
    assert_eq!(project["ty"], serde_json::json!({"var": 0}));
    let converted = &function("main:main.materialize")["body"][0]["value"];
    assert_eq!(converted["callee"]["name"], "Str.fromString");
    assert_eq!(converted["args"][0]["callee"]["name"], "std:std.concatLit");
    assert_eq!(
        main["impls"][0]["supers"],
        serde_json::json!([{"given": 0}, {"given": 0}])
    );
}

#[test]
fn a_staged_struct_field_is_a_staged_projection() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        r#"pragma solcore;
import * from std;
struct P { x: word; y: word; }
struct Q { inner: P; z: word; }
function staged(comptime q: Q) returns (comptime<word>) { return q.inner.y; }
"#,
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = main["functions"].as_array().unwrap();
    let staged = functions
        .iter()
        .find(|f| f["name"] == "main:main.staged")
        .unwrap();
    let outer = &staged["body"][0]["value"];
    let inner = &outer["base"];
    assert_eq!(outer["k"], "project");
    assert_eq!(
        (&outer["adt"], &outer["ctor"], &outer["field"]),
        (
            &serde_json::json!("main:main.P"),
            &serde_json::json!(0),
            &serde_json::json!(1)
        )
    );
    assert_eq!(
        outer["ty"],
        serde_json::json!({"comptime": {"builtin": "word"}})
    );
    assert_eq!(inner["k"], "project");
    assert_eq!(
        (&inner["adt"], &inner["field"]),
        (&serde_json::json!("main:main.Q"), &serde_json::json!(0))
    );
    assert_eq!(
        inner["ty"],
        serde_json::json!({"comptime": {"adt": "main:main.P", "args": []}})
    );
    assert_eq!(
        inner["base"],
        serde_json::json!({
            "k": "param",
            "index": 0,
            "name": "q",
            "ty": {"comptime": {"adt": "main:main.Q", "args": []}},
        })
    );
}

#[test]
fn signed_literals_keep_their_value_and_conversion_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    let minima = [
        (8, "-128"),
        (16, "-32768"),
        (32, "-2147483648"),
        (64, "-9223372036854775808"),
        (128, "-170141183460469231731687303715884105728"),
        (
            256,
            "-57896044618658097711785492504343953926634992332820282019728792003956564819968",
        ),
    ];
    let mut source =
        String::from("pragma solcore;\nimport * from std;\nimport * from std.signed;\n");
    for (bits, min) in minima {
        source.push_str(&format!(
            "function min{bits}() returns (int{bits}) {{ return {min}; }}\n\
             function one{bits}() returns (int{bits}) {{ return -1; }}\n"
        ));
    }
    source.push_str(
        "function hex() returns (int16) { return -0x80; }\n\
         function zero() returns (int8) { return -0x0; }\n\
         function neg(x: int8) returns (int8) { return -x; }\n\
         function sub(x: int8) returns (int8) { return 0 - x; }\n",
    );
    fs::write(&entry, source).unwrap();
    let docs = emit_sail_documents(&entry);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let functions = main["functions"].as_array().unwrap();
    let returned = |name: &str| {
        let qualified = format!("main:main.{name}");
        let function = functions.iter().find(|f| f["name"] == qualified).unwrap();
        &function["body"][0]["value"]
    };
    let literal = |bits: u32, value: &str| {
        serde_json::json!({
            "k": "lit", "int": value,
            "via": { "impl": format!("std:signed.impl#Int<int{bits}>"), "tyArgs": [], "sub": [] },
            "ty": { "adt": format!("std:signed.int{bits}"), "args": [] }
        })
    };
    for (bits, min) in minima {
        assert_eq!(returned(&format!("min{bits}")), &literal(bits, min));
        assert_eq!(returned(&format!("one{bits}")), &literal(bits, "-1"));
    }
    assert_eq!(returned("hex"), &literal(16, "-128"));
    assert_eq!(returned("zero"), &literal(8, "0"));
    let neg = returned("neg");
    assert_eq!(neg, returned("sub"));
    assert_eq!(neg["means"]["callee"]["trait"], "std:std.Sub");
    assert_eq!(neg["means"]["callee"]["method"], "sub");
    assert_eq!(neg["means"]["args"][0], literal(8, "0"));
    assert_eq!(neg["means"]["args"][1]["name"], "x");
}

#[test]
fn function_values_keep_type_arguments_that_appear_only_in_constraints() {
    let input = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../specialize/tests/fixtures/function_value_evidence/main.sol");
    let docs = emit_sail_documents(&input);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    for (caller, expected) in [
        (
            "main:a.localA",
            serde_json::json!([{"adt":"main:a.AWord","args":[]},{"builtin":"word"}]),
        ),
        (
            "main:b.localB",
            serde_json::json!([{"adt":"main:b.BWord","args":[]},{"builtin":"bool"}]),
        ),
        (
            "main:base.genericValue",
            serde_json::json!([{"var":0},{"var":1}]),
        ),
    ] {
        let function = main["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|function| function["name"] == caller)
            .unwrap();
        let reference = &function["body"][0]["init"];
        assert_eq!(reference["name"], "main:base.run");
        assert_eq!(reference["tyArgs"], expected, "{caller}");
    }
}

#[test]
fn unreachable_std_errors_and_warnings_stop_sail_emission() {
    let dir = tempfile::tempdir().unwrap();
    let std_root = dir.path().join("std");
    fs::create_dir_all(std_root.join("nested")).unwrap();
    fs::write(
        std_root.join("owner.sol"),
        "pragma solcore; export { Fee }; trait Fee<t> { function fee(x: t) returns (word); }",
    )
    .unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore; function f() returns (word) { return 1; }",
    )
    .unwrap();
    for (source, expected) in [
        (
            "function broken() returns (word) { return missing; }",
            "missing",
        ),
        (
            "import { Fee } from std.owner;
             impl Fee<word> { function fee(x: word) returns (word) { return x; } }",
            "error[SC0246]",
        ),
        (
            "enum Flag { Off, On }
             function pick(x: Flag) returns (word) {
                 match (x) {
                     case Flag.Off { return 0; }
                     case Flag.Off { return 1; }
                     default { return 0; }
                 }
             }",
            "warning[SC0303]",
        ),
    ] {
        fs::write(
            std_root.join("nested/broken.sol"),
            format!("pragma solcore;\n{source}"),
        )
        .unwrap();
        let mut cli = Command::new(env!("CARGO_BIN_EXE_solcore-driver"));
        cli.arg("--std-root")
            .arg(&std_root)
            .arg(&entry)
            .current_dir(dir.path());
        assert!(cli.output().unwrap().status.success());
        let output = cli.arg("--emit-sail").output().unwrap();
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(!output.status.success());
        assert!(
            error.contains("cannot emit SAIL document for std.nested.broken")
                && error.contains(expected),
            "{error}"
        );
        assert!(!dir.path().join("std.sail.json").exists());
        assert!(!dir.path().join("main.sail.json").exists());
    }
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../../tests/e2e", glob: "**/main.sol")]
#[dir_test_attr(
    #[ignore = "every e2e fixture writes std's whole document; CI's E2E job runs it with the e2e profile"]
)]
fn sail_documents_are_well_formed(fixture: Fixture<&str>) {
    let docs = emit_sail_documents(Path::new(fixture.path()));
    assert!(
        docs["std.sail.json"] == include_str!("fixtures/sail/std.sail.json"),
        "{} emitted a different std document",
        fixture.path()
    );
    check_sail_documents(&docs);
}

#[test]
fn storage_index_with_comptime_key_has_the_instantiated_lidx_signature() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(
        &entry,
        "pragma solcore;
import * from std;
import * from std.dispatch;
contract Example {
    balances: mapping(address => uint256);
    function set(comptime key: address, value: uint256) { balances[key] = value; }
}
",
    )
    .unwrap();
    let docs = emit_sail_documents(&entry);
    assert!(docs["main.sail.json"].contains(r#""k":"fn","name":"std:std.lidx""#));
    check_sail_documents(&docs);
}

#[test]
fn an_imported_module_indexes_a_storage_parameter_in_its_own_scope() {
    // `main.sol` imports `bank` alone, so std's `storage` and its index traits
    // are not in the entry's scope. `bank`'s bodies are still inferred in
    // `bank`'s scope: each is written, as it is with `bank.sol` as the entry.
    let dir = tempfile::tempdir().unwrap();
    let bank = dir.path().join("bank.sol");
    fs::write(
        &bank,
        "pragma solcore;
import * from std;
import * from std.dispatch;
export { credit };
function credit(balances: storage<mapping(address => uint256)>, to: address, amount: uint256) {
    balances[to] = balances[to] + amount;
}
contract Bank {
    balances: mapping(address => uint256);
    function deposit(to: address, amount: uint256) {
        credit(balances, to, amount);
    }
}
",
    )
    .unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(&entry, "pragma solcore;\nimport bank;\n").unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    for f in main["functions"].as_array().unwrap() {
        assert!(f["body"].is_array(), "{}: {}", f["name"], f["refused"]);
    }
    let own: Value = serde_json::from_str(&emit_sail_documents(&bank)["main.sail.json"]).unwrap();
    for name in ["main:bank.credit", "main:bank.Bank.deposit"] {
        assert_eq!(
            sail_function(&main, name),
            sail_function(&own, name),
            "{name}"
        );
    }
}

/// Writes `source` as `module.sol` and a `main.sol` that imports it alone,
/// and checks that each of `names` is written from `main.sol` as it is with
/// `module.sol` as the entry. `main.sol` imports no std module, so an alias
/// of `module.sol` naming std's or its own types expands only in its own
/// module's scope.
fn check_imported_module_writes(module: &str, source: &str, names: &[&str]) {
    let dir = tempfile::tempdir().unwrap();
    let own_entry = dir.path().join(format!("{module}.sol"));
    fs::write(&own_entry, source).unwrap();
    let entry = dir.path().join("main.sol");
    fs::write(&entry, format!("pragma solcore;\nimport {module};\n")).unwrap();
    let docs = emit_sail_documents(&entry);
    check_sail_documents(&docs);
    let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
    let own: Value =
        serde_json::from_str(&emit_sail_documents(&own_entry)["main.sail.json"]).unwrap();
    for name in names {
        let written = sail_function(&main, name);
        assert!(written["body"].is_array(), "{name}: {}", written["refused"]);
        assert_eq!(written, sail_function(&own, name), "{name}");
    }
}

#[test]
fn an_imported_module_expands_a_proxy_alias_in_its_own_scope() {
    // tests/e2e/abi-tuple-selector's `tupleSelector`: `Descriptor` names
    // std.dispatch's `Method` and the module's own `F` and `Wrapped`.
    check_imported_module_writes(
        "pair",
        "pragma solcore;
import * from std;
import * from std.dispatch;
enum F {}
impl SigString<F> {
    function sigStr(p: Proxy<F>) returns (string) { return \"f\"; }
}
type Wrapped = TupleValue<(uint256, uint256)>;
type Descriptor = Method<F, NonPayable, Wrapped, uint256, function (Wrapped) returns (uint256)>;
contract Pair {
    function tupleSelector() public returns (bytes4) { return Selector.compute(@Descriptor); }
}
",
        &["main:pair.Pair.tupleSelector"],
    );
}

#[test]
fn an_imported_module_expands_a_proxy_alias_argument_in_its_own_scope() {
    // tests/e2e/abi-method-fields's `descriptors`: the alias's proxy is a
    // generic function's argument.
    check_imported_module_writes(
        "fields",
        "pragma solcore;
import * from std;
import * from std.dispatch;
enum O {}
impl SigString<O> {
    function sigStr(p: Proxy<O>) returns (string) { return \"o\"; }
}
type D = Method<O, NonPayable, uint256, uint256, function (uint256) returns (uint256)>;
function selectorFor<t>(p: Proxy<t>) returns (word) where t: Selector {
    return Typedef.rep(Selector.compute(p));
}
contract C {
    function descriptor() public returns (uint256) { return uint256(selectorFor(@D)); }
}
",
        &["main:fields.C.descriptor"],
    );
}

#[test]
fn an_imported_contract_dispatches_an_alias_parameter_in_its_own_scope() {
    // tests/e2e/abi-tuple-wire's dispatcher: `PairAlias` names std's `memory`.
    check_imported_module_writes(
        "wire",
        "pragma solcore;
import * from std;
import * from std.dispatch;
type PairAlias = (uint256, memory<string>);
contract Wire {
    function aliasArg(x: PairAlias) public returns (uint256) {
        match (x) {
            case (a, b) { return a + uint256(strlen(b)); }
        }
    }
}
",
        &["main:wire.Wire.$solcore$dispatch$main"],
    );
}

/// Every document is well formed, and no impl row is refused: an impl gives each superclass of
/// its trait from its own head and premises, so every row states its superclasses.
fn check_sail_documents(docs: &BTreeMap<String, String>) {
    let docs: BTreeMap<_, _> = docs
        .iter()
        .map(|(file, text)| {
            let doc: Value = serde_json::from_str(text)
                .unwrap_or_else(|err| panic!("{file} is invalid JSON: {err}"));
            let library = sail::string(&doc["library"]);
            assert_eq!(file, &format!("{library}.sail.json"));
            (library.to_owned(), doc)
        })
        .collect();
    for doc in docs.values() {
        for f in doc["functions"].as_array().unwrap() {
            if f["origin"]["generated"]["kind"] == "ContractDispatchAdapter" {
                assert!(
                    f["body"].is_array(),
                    "incomplete ABI adapter {}: {}",
                    f["name"],
                    f["refused"]
                );
            }
        }
    }
    let refused: Vec<_> = docs
        .values()
        .flat_map(|doc| doc["impls"].as_array().unwrap())
        .filter(|imp| imp.get("refused").is_some())
        .map(|imp| sail::string(&imp["name"]))
        .collect();
    assert_eq!(refused, Vec::<&str>::new(), "refused impls");
    sail::check_sail_documents(&docs);
}

fn check_golden_documents(fixture: &str) {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let input = manifest.join(format!("../../tests/e2e/{fixture}/main.sol"));
    let docs = emit_sail_documents(&input);
    assert_eq!(
        docs.keys().collect::<Vec<_>>(),
        ["main.sail.json", "std.sail.json"]
    );
    for (file, actual) in docs {
        let golden = manifest.join("tests/fixtures/sail");
        let path = if file == "std.sail.json" {
            golden.join(file)
        } else {
            golden.join(format!("{fixture}.sail.json"))
        };
        let expected = fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("cannot read {}: {err}", path.display()));
        if actual != expected {
            let line = actual
                .split_inclusive('\n')
                .zip(expected.split_inclusive('\n'))
                .position(|(actual, expected)| actual != expected)
                .unwrap_or_else(|| actual.lines().count().min(expected.lines().count()));
            panic!(
                "{} differs from the golden file at line {}",
                path.display(),
                line + 1
            );
        }
    }
}

fn emit_sail_documents(input: &Path) -> BTreeMap<String, String> {
    emit_sail_with_args(input, &[])
}

fn emit_sail_with_args(input: &Path, args: &[&str]) -> BTreeMap<String, String> {
    let dir = tempfile::tempdir().expect("create SAIL document output directory");
    let std_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let output = Command::new(env!("CARGO_BIN_EXE_solcore-driver"))
        .args(["--emit-sail", "--color=never", "--std-root"])
        .arg(std_root)
        .args(args)
        .arg("--output-dir")
        .arg(dir.path())
        .arg(input)
        .output()
        .expect("run driver with --emit-sail");
    assert!(
        output.status.success(),
        "{} exited with {}\nstdout:\n{}\nstderr:\n{}",
        input.display(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let docs: BTreeMap<_, _> = fs::read_dir(dir.path())
        .expect("list SAIL documents")
        .map(|entry| {
            let entry = entry.expect("read SAIL document directory entry");
            let file = entry.file_name().into_string().expect("UTF-8 filename");
            assert!(file.ends_with(".sail.json"), "unexpected output {file}");
            let text = fs::read_to_string(entry.path()).expect("read SAIL document");
            (file, text)
        })
        .collect();
    assert!(
        docs.contains_key("main.sail.json"),
        "{} emitted no main document",
        input.display()
    );
    docs
}

/// Two impls whose heads print the same, because two imported types or two
/// imported traits have one name, have distinct names, and evidence names the
/// one type checking selected.
#[test]
fn impls_whose_heads_print_the_same_have_distinct_names() {
    for (left, right, main, selected) in [
        (
            "export { T(*) }; enum T { A }",
            "export { T(*) }; enum T { B }",
            "import { T as A } from left;
             import { T as B } from right;
             trait Val<t> { function val(x: t) returns (word); }
             impl Val<A> { function val(x: A) returns (word) { return 1; } }
             impl Val<B> { function val(x: B) returns (word) { return 2; } }
             function main() returns (word) { return Val.val(B.B()); }",
            serde_json::json!({"adt": "main:right.T", "args": []}),
        ),
        (
            "export { Val }; trait Val<t> { function val(x: t) returns (word); }",
            "export { Val }; trait Val<t> { function val(x: t) returns (word); }",
            "import { Val as L } from left;
             import { Val as R } from right;
             enum Mine { M }
             impl L<Mine> { function val(x: Mine) returns (word) { return 1; } }
             impl R<Mine> { function val(x: Mine) returns (word) { return 2; } }
             function main() returns (word) { return R.val(Mine.M()); }",
            serde_json::json!("main:right.Val"),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        for (name, source) in [("left.sol", left), ("right.sol", right), ("main.sol", main)] {
            fs::write(
                dir.path().join(name),
                format!("pragma solcore;\n{source}\n"),
            )
            .unwrap();
        }
        let docs = emit_sail_documents(&dir.path().join("main.sol"));
        check_sail_documents(&docs);
        let main: Value = serde_json::from_str(&docs["main.sail.json"]).unwrap();
        let names = main["impls"]
            .as_array()
            .unwrap()
            .iter()
            .map(|imp| sail::string(&imp["name"]).to_owned())
            .collect::<Vec<_>>();
        let [first, second] = names.as_slice() else {
            panic!("two impls: {names:?}")
        };
        assert_eq!(first.to_owned() + "#1", *second);
        for name in &names {
            let method = &sail_impl(&main, name)["methods"][0]["function"];
            assert_eq!(*method, format!("{name}.val"));
            sail_function(&main, sail::string(method));
        }
        // The impl for the right module's type or trait is the selected one.
        let chosen = names
            .iter()
            .find(|name| {
                let head = &sail_impl(&main, name)["head"];
                head["trait"] == selected || head["main"] == selected
            })
            .unwrap_or_else(|| panic!("no impl has {selected}"));
        assert_eq!(
            impls_in(sail_function(&main, "main:main.main")),
            [chosen.clone()].into()
        );
    }
}
