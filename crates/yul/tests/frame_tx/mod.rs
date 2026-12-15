use super::*;

#[test]
fn frame_transaction_opcodes_are_emitted_through_verbatim() {
    let yul = render_source_for(
        "frame_validator",
        include_str!("../../../test-utils/tests/fixtures/frame_tx/frame_validator.sol"),
        EvmVersion::Bogota.into(),
    );

    assert!(yul.contains("verbatim_1i_1o(hex\"b0\", "), "{yul}");
    assert!(yul.contains("verbatim_3i_1o(hex\"b4\", "), "{yul}");
    assert!(yul.contains("verbatim_3i_0o(hex\"aa\", "), "{yul}");
    insta::assert_snapshot!("frame_validator_verbatim", yul);
}

#[test]
fn verbatim_opcodes_keep_their_argument_order() {
    for (name, source, target, expected) in [
        (
            "verbatim_opcodes",
            r#"pragma solcore;
contract C {
  function main() returns (word) {
    let a: word;
    let b: word;
    let c: word;
    let d: word;
    assembly {
      a := txparam(8)
      b := framedataload(1, 2)
      framedatacopy(3, 4, 5, 6)
      c := frameparam(7, 8)
      d := hasclaim(9, 10, 11)
      d := setcodefrom(d)
      approve(12, 13, 14)
    }
    return a;
  }
}
"#,
            "bogota-7851+8298",
            &[
                "verbatim_1i_1o(hex\"b0\", 8)",
                "verbatim_2i_1o(hex\"b1\", 1, 2)",
                "verbatim_4i_0o(hex\"b2\", 3, 4, 5, 6)",
                "verbatim_2i_1o(hex\"b3\", 7, 8)",
                "verbatim_3i_1o(hex\"b4\", 9, 10, 11)",
                "verbatim_1i_1o(hex\"a7\", ",
                "verbatim_3i_0o(hex\"aa\", 12, 13, 14)",
            ][..],
        ),
        (
            "verbatim_transaction_trace",
            include_str!("../../../test-utils/tests/fixtures/frame_tx/transaction_trace.sol"),
            "bogota+7906",
            &[
                "verbatim_2i_1o(hex\"b6\", 7, 9)",
                "verbatim_4i_0o(hex\"b7\", 1, 2, 3, 4)",
            ][..],
        ),
        (
            "setselfdelegate",
            r#"pragma solcore;
contract C {
    function main() returns (()) {
        assembly { setselfdelegate(119) }
    }
}
"#,
            "bogota",
            &["verbatim_1i_0o(hex\"a7\", 119)"][..],
        ),
    ] {
        let yul = render_source_for(name, source, target.parse().unwrap());
        for instruction in expected {
            assert!(
                yul.contains(instruction),
                "{name}: {instruction} missing:\n{yul}"
            );
        }
    }
}

#[test]
fn user_function_named_approve_coexists_with_the_approve_builtin() {
    let yul = render_source_for(
        "approve_coexists",
        include_str!("../../../test-utils/tests/fixtures/frame_tx/approve_coexists.sol"),
        EvmVersion::Bogota.into(),
    );

    assert!(yul.contains("verbatim_3i_0o(hex\"aa\", 0, 0, 3)"), "{yul}");
    assert!(yul.contains("_Token_approve_"), "{yul}");
}

#[test]
fn transaction_trace_wrappers_are_emitted_through_verbatim() {
    let yul = render_source_for(
        "transaction_trace_wrappers",
        include_str!("../../../test-utils/tests/fixtures/frame_tx/trace_wrappers.sol"),
        "bogota+7906".parse().unwrap(),
    );

    assert!(yul.contains("verbatim_2i_1o(hex\"b6\", "), "{yul}");
    assert!(yul.contains("verbatim_4i_0o(hex\"b7\", "), "{yul}");
    const TX_TRACE_EVENT_DATA_LEN: u8 = 0x18;
    assert!(
        yul.contains(&format!("({TX_TRACE_EVENT_DATA_LEN}, 0)")),
        "{yul}"
    );
}
