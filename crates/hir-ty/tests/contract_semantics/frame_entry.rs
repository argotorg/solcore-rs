use super::*;

/// The source of the post-quantum account of the frame transaction library.
const PQ_WALLET: &str = include_str!("../../../test-utils/tests/fixtures/frame_tx/pq_wallet.sol");

#[test]
fn pq_wallet_dispatch_surface() {
    let (db, key) = db_with_std(PQ_WALLET);
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "PqWallet"));

    assert!(surface.diagnostics.is_empty(), "{:?}", surface.diagnostics);
    let signatures = surface
        .methods
        .iter()
        .map(|method| (method.signature.as_str(), method.selector.to_hex()))
        .collect::<Vec<_>>();
    assert_eq!(
        signatures,
        [
            ("validate()", "0x6901f668".to_owned()),
            ("rotate(bytes32)", "0x5858d7c2".to_owned()),
        ]
    );
    let validate = &surface.methods[0];
    assert!(validate.inputs.is_empty());
    assert!(validate.outputs.is_empty());
    let rotate = &surface.methods[1];
    assert_eq!(rotate.inputs.len(), 1);
    assert_eq!(rotate.inputs[0].name, "key");
    assert_eq!(rotate.inputs[0].ty.to_string(), "bytes32");
    assert!(rotate.outputs.is_empty());
    // A call with empty call data is a plain transfer of ether, accepted by the
    // payable fallback; there is no other entry for it.
    let DispatchFallback::Explicit { payable, .. } = &surface.fallback else {
        panic!("expected explicit fallback: {:?}", surface.fallback);
    };
    assert!(*payable);
}

#[test]
fn pq_wallet_abi_json() {
    let (db, key) = db_with_std(PQ_WALLET);
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let abi = contract_abi_json(&db, module, contract_named(&db, module, "PqWallet"))
        .expect("the account has an ABI");
    // `validate` has no inputs and no outputs: its context is supplied by the
    // dispatcher and its Grant leaves the frame by APPROVE. `rotate` has the
    // one ABI input after its context. The payable fallback is the
    // entry for a plain transfer of ether.
    let expected = r#"[
  {
    "inputs": [
      {
        "internalType": "bytes32",
        "name": "key",
        "type": "bytes32"
      }
    ],
    "stateMutability": "nonpayable",
    "type": "constructor"
  },
  {
    "inputs": [],
    "name": "validate",
    "outputs": [],
    "stateMutability": "nonpayable",
    "type": "function"
  },
  {
    "inputs": [
      {
        "internalType": "bytes32",
        "name": "key",
        "type": "bytes32"
      }
    ],
    "name": "rotate",
    "outputs": [],
    "stateMutability": "nonpayable",
    "type": "function"
  },
  {
    "stateMutability": "payable",
    "type": "fallback"
  }
]
"#;
    assert_eq!(abi, expected);
}

fn fixture_name(fixture: &Fixture<&str>) -> &'static str {
    std::path::Path::new(fixture.path())
        .parent()
        .and_then(std::path::Path::file_name)
        .and_then(|name| name.to_str())
        .expect("named fixture directory")
}

fn frame_diagnostics(source: &str) -> Vec<Diagnostic> {
    let (db, key) = db_with_std(source);
    solcore_hir_ty::collect_frontend_diagnostics(&db, module_id_from_key(&db, &key))
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/frame_gallery", glob: "**/main.sol")]
fn frame_context_type_checking(fixture: Fixture<&str>) {
    enum Expected {
        Accepted,
        Exact(&'static str, &'static str),
        ExactPair([(&'static str, &'static str); 2]),
        Constraint(&'static [&'static str]),
        IncludesConstraint(&'static [&'static str]),
    }
    use Expected::*;

    let name = fixture_name(&fixture);
    let expected = match name {
        "uninitialized_context_compiles_and_fails_closed" => Accepted,
        "verifier_from_input" | "qualified_claim" => Exact(
            "SC0122",
            "constructor `Claim.Claim` is not exported by module `std.frame`",
        ),
        "qualified_verify" | "unqualified_verify" | "verify_pattern" => Exact(
            "SC0122",
            "constructor `Verify.Verify` is not exported by module `std.frame`",
        ),
        "zero_message" => Exact("SC0201", "type mismatch: expected Msg, found numeric"),
        "no_context" => Exact("SC0207", "cannot satisfy trait constraint: (): TxView"),
        // The existing call checker reports both arity and the first argument's type.
        "delivery_takes_no_scope" => ExactPair([
            ("SC0203", "call expects 1 argument, but 2 were provided"),
            ("SC0201", "type mismatch: expected Grant, found numeric"),
        ]),
        "user_grant_context_cannot_name_a_scope" => {
            Exact("SC0202", "undefined name: GrantContext.requestedScope")
        }
        "grant_without_context" => IncludesConstraint(&["RunContract", "approveAll", "Grant"]),
        "payable_grant" => Constraint(&["RunContract", "approveAll", "Payable", "Grant"]),
        "self_call_grant" => Constraint(&["RunContract", "approveAll", "SelfCall", "Grant"]),
        "two_contexts" => Constraint(&[
            "RunContract",
            "approveAll",
            "pair<SelfCall, Verify<",
            "Grant",
        ]),
        _ => panic!("missing expectation for {name}"),
    };
    let diagnostics = frame_diagnostics(fixture.content());
    let has_constraint = |diagnostic: &Diagnostic, fragments: &[&str]| {
        diagnostic.code.as_deref() == Some("SC0207")
            && fragments
                .iter()
                .all(|fragment| diagnostic.message.contains(fragment))
    };
    let accepted = match expected {
        Accepted => diagnostics.is_empty(),
        Exact(code, message) => matches!(diagnostics.as_slice(), [diagnostic]
            if diagnostic.code.as_deref() == Some(code) && diagnostic.message == message),
        ExactPair(expected) => diagnostics
            .iter()
            .map(|diagnostic| (diagnostic.code.as_deref(), diagnostic.message.as_str()))
            .eq(expected.map(|(code, message)| (Some(code), message))),
        Constraint(fragments) => matches!(diagnostics.as_slice(), [diagnostic]
            if has_constraint(diagnostic, fragments)),
        IncludesConstraint(fragments) => diagnostics
            .iter()
            .any(|diagnostic| has_constraint(diagnostic, fragments)),
    };
    assert!(accepted, "{name}: {diagnostics:#?}");
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/tests/fixtures/entry_type/declaration",
    glob: "**/main.sol"
)]
fn dispatch_role_declarations(fixture: Fixture<&str>) {
    let name = fixture_name(&fixture);
    if name == "dispatch_role_types_get_no_derived_generic" {
        let (db, key) = db_with_std(fixture.content());
        let diagnostics = diagnostics_for_module(&db, &key);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:#?}");
        };
        assert_eq!(diagnostic.code.as_deref(), Some("SC0231"));
        assert_eq!(
            diagnostic.message,
            "`Generic` instance for `Ctx` cannot be declared, because dispatch supplies `Ctx`"
        );

        let (control, _) = fixture.content().split_once("impl EntryContext").unwrap();
        let (db, key) = db_with_std(control);
        let diagnostics = diagnostics_for_module(&db, &key);
        assert!(diagnostics.iter().any(|diagnostic| {
            diagnostic.code.as_deref() == Some(DiagnosticCode::TYPECK_GENERIC_DERIVE_CONFLICT)
                && diagnostic.message.contains("manual Generic impl")
        }));
        return;
    }

    let (db, key) = db_with_std(fixture.content());
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "Entry"));
    let method = &surface.methods[0];
    if name == "after_an_abi_parameter_is_refused" {
        let [diagnostic] = surface.diagnostics.as_slice() else {
            panic!("{:?}", surface.diagnostics);
        };
        assert_eq!(
            diagnostic.code.as_deref(),
            Some(DiagnosticCode::TYPECK_CONTRACT_ENTRY_PARAMETER)
        );
        assert!(
            diagnostic
                .message
                .contains("must come before the ABI parameters")
        );
        let [label] = diagnostic.labels.as_slice() else {
            panic!("expected one parameter label: {diagnostic:?}");
        };
        assert!(label.is_primary());
        let span = label.span().resolve_to_absolute(&db);
        assert_eq!(
            &fixture.content()[span.start.as_usize()..span.end.as_usize()],
            "c: Ctx"
        );
        assert_eq!(method.signature, "h(uint256)");
        return;
    }

    assert!(surface.diagnostics.is_empty(), "{:?}", surface.diagnostics);
    match name {
        "parameters_are_absent_from_the_dispatch_surface" => {
            assert_eq!(method.signature, "f(uint256)");
            let [input] = method.inputs.as_slice() else {
                panic!("{:?}", method.inputs);
            };
            assert_eq!(input.name, "x");
            assert_eq!(input.ty.to_string(), "uint256");
            assert_eq!(method.selector.to_hex(), "0xb3de648b");
        }
        "only_parameter_gives_an_empty_signature" => {
            assert_eq!(method.signature, "g()");
            assert!(method.inputs.is_empty());
            assert_eq!(method.selector.to_hex(), "0xe2179b8e");
        }
        "results_have_no_abi_outputs" => assert!(method.outputs.is_empty()),
        _ => panic!("missing expectation for {name}"),
    }
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/tests/fixtures/entry_type/user_module",
    glob: "**/main.sol"
)]
fn dispatch_roles_in_user_modules(fixture: Fixture<&str>) {
    let name = fixture_name(&fixture);
    let (signature, inputs, output_count) = match name {
        "entry_context_with_abi_evidence_is_refused"
        | "removed_entry_type_pragma_has_no_meaning" => ("f(uint256)", &["x"][..], 1),
        "deliver_type_with_abi_evidence_is_refused" => ("g()", &[][..], 0),
        "user_entry_type_grant_is_the_frames_own_request" => ("validate()", &[][..], 0),
        _ => panic!("missing expectation for {name}"),
    };
    let (classes, ty, action): (&[&str], _, _) = match name {
        "entry_context_with_abi_evidence_is_refused" => (
            &["ABIAttribs", "ABIDecode", "SigString"],
            "Hidden",
            "supplies",
        ),
        "deliver_type_with_abi_evidence_is_refused" => {
            (&["ABIAttribs", "ABIEncode", "SigString"], "Out", "delivers")
        }
        _ => (&[], "", ""),
    };
    let diagnostics = frame_diagnostics(fixture.content());
    assert_eq!(diagnostics.len(), classes.len(), "{name}: {diagnostics:#?}");
    for (diagnostic, class) in diagnostics.iter().zip(classes) {
        assert_eq!(diagnostic.code.as_deref(), Some("SC0231"));
        assert_eq!(
            diagnostic.message,
            format!(
                "`{class}` instance for `{ty}` cannot be declared, because dispatch {action} `{ty}`"
            )
        );
    }

    let (db, key) = db_with_std(fixture.content());
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "C"));
    assert!(
        surface.diagnostics.is_empty(),
        "{name}: {:?}",
        surface.diagnostics
    );
    let [method] = surface.methods.as_slice() else {
        panic!("{name}: {:?}", surface.methods);
    };
    assert_eq!(method.signature, signature);
    assert_eq!(
        method
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        inputs
    );
    assert_eq!(method.outputs.len(), output_count);
}

#[test]
fn entry_context_instance_elsewhere_is_refused() {
    let (mut db, key) = db_with_std(
        r#"pragma solcore;
import * from std;
import { Ctx } from lib;

impl EntryContext<Ctx> {
    function enter(p: Proxy<Ctx>) returns (Ctx) {
        return Ctx;
    }
}
"#,
    );
    insert_module_source(
        &mut db,
        ModuleKey {
            library: LibraryId::Main,
            logical_path: vec!["lib".to_owned()],
        },
        "/main/lib.sol",
        "pragma solcore; export { Ctx(*) }; enum Ctx { Ctx }",
    );
    let diagnostics = diagnostics_for_module(&db, &key);
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.code.as_deref() == Some(DiagnosticCode::TYPECK_DISPATCH_ROLE_INSTANCE)
                && diagnostic.message
                    == "`EntryContext` instance must be for a data type declared in this module"
        }),
        "{diagnostics:#?}"
    );
}

#[test]
fn entry_context_for_a_tuple_is_refused() {
    let diagnostics = frame_diagnostics(
        r#"pragma solcore;
import * from std;

enum Ctx { Ctx }

impl EntryContext<(Ctx, uint256)> {
    function enter(p: Proxy<(Ctx, uint256)>) returns ((Ctx, uint256)) {
        return (Ctx, uint256(0));
    }
}
"#,
    );
    let [diagnostic] = diagnostics.as_slice() else {
        panic!("{diagnostics:#?}");
    };
    assert_eq!(
        diagnostic.code.as_deref(),
        Some(DiagnosticCode::TYPECK_DISPATCH_ROLE_INSTANCE)
    );
    assert_eq!(
        diagnostic.message,
        "`EntryContext` instance must be for a data type declared in this module"
    );
}

#[test]
fn two_leading_contexts_with_a_verdict_are_accepted() {
    let source = r#"pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

contract C {
    function check(s: SelfCall, v: Verify<SelfPaid>) public returns (Verdict) {
        return holds(true);
    }
}
"#;
    let (db, key) = db_with_std(source);
    let diagnostics = diagnostics_for_module(&db, &key);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "C"));
    assert!(surface.diagnostics.is_empty(), "{:?}", surface.diagnostics);
    let [method] = surface.methods.as_slice() else {
        panic!("{:?}", surface.methods);
    };
    assert_eq!(method.signature, "check()");
    assert!(method.inputs.is_empty());
    assert!(method.outputs.is_empty());
}
