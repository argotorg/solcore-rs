use super::*;

const OP_CALLER: u8 = 0x33;
const OP_PUSH1: u8 = 0x60;
const OP_PUSH32: u8 = 0x7f;
const OP_SETSELFDELEGATE: u8 = 0xa7;
const OP_APPROVE: u8 = 0xaa;
const OP_TXPARAM: u8 = 0xb0;
const OP_FRAMEDATALOAD: u8 = 0xb1;
const OP_FRAMEPARAM: u8 = 0xb3;
const OP_HASCLAIM: u8 = 0xb4;
const OP_TXTRACE: u8 = 0xb6;
const OP_EVENTDATACOPY: u8 = 0xb7;

fn opcode_offsets(bytes: &[u8]) -> impl Iterator<Item = (usize, u8)> {
    let mut offset = 0;
    std::iter::from_fn(move || {
        let opcode = *bytes.get(offset)?;
        let start = offset;
        offset += 1;
        if (OP_PUSH1..=OP_PUSH32).contains(&opcode) {
            offset += usize::from(opcode - OP_PUSH1 + 1);
        }
        Some((start, opcode))
    })
}

const FRAME_VALIDATOR: &str =
    include_str!("../../../test-utils/tests/fixtures/frame_tx/frame_validator.sol");

fn assert_block_terminator(ir: &str, inst: &str) {
    assert!(ir.contains(inst), "{inst} missing:\n{ir}");
    assert!(
        !ir.contains(&format!("= {inst}")),
        "{inst} must produce no result:\n{ir}"
    );
    let after = ir
        .split_once(inst)
        .expect("instruction present")
        .1
        .split_once(";\n")
        .expect("end of instruction")
        .1;
    assert!(
        after.trim_start_matches(' ').starts_with('\n') || after.starts_with('}'),
        "{inst}is not a block terminator:\n{ir}"
    );
}

#[test]
fn frame_transaction_validator_lowers_to_bogota_instructions() {
    let (_, ir) = lower_source_for(FRAME_VALIDATOR, EvmVersion::Bogota);

    assert!(ir.contains("target = \"evm-ethereum-bogota\""), "{ir}");
    assert!(ir.contains("evm_tx_param "), "{ir}");
    assert!(ir.contains("evm_has_claim "), "{ir}");
    assert_block_terminator(&ir, "evm_approve ");
    insta::assert_snapshot!("frame_validator_bogota_ir", ir);
}

const FRAME_ACCOUNT: &str = include_str!("../fixtures/frame_tx/frame_account.sol");
const PQ_WALLET: &str = include_str!("../../../test-utils/tests/fixtures/frame_tx/pq_wallet.sol");

#[test]
fn frame_contracts_compile_to_bogota_runtime() {
    for (name, source, file_urls, optimizations, opcodes, snapshot) in [
        (
            "frame validator",
            FRAME_VALIDATOR,
            false,
            &[OptLevel::O0][..],
            &[OP_TXPARAM, OP_HASCLAIM, OP_APPROVE][..],
            None,
        ),
        (
            "frame account",
            FRAME_ACCOUNT,
            true,
            &[OptLevel::O0, OptLevel::O2][..],
            &[
                OP_TXPARAM,
                OP_FRAMEDATALOAD,
                OP_FRAMEPARAM,
                OP_HASCLAIM,
                OP_APPROVE,
            ][..],
            Some("frame_account_bogota_runtime_o2"),
        ),
        (
            "post-quantum wallet",
            PQ_WALLET,
            true,
            &[OptLevel::O0, OptLevel::O2][..],
            &[
                OP_CALLER,
                OP_TXPARAM,
                OP_FRAMEPARAM,
                OP_HASCLAIM,
                OP_APPROVE,
            ][..],
            Some("pq_wallet_bogota_runtime_o2"),
        ),
    ] {
        for &opt_level in optimizations {
            let (module, _) = lower_source_target(source, file_urls, EvmVersion::Bogota);
            let bytes = compile_section_bytes(module, opt_level, "runtime");
            for &expected in opcodes {
                assert!(
                    opcode_offsets(&bytes).any(|(_, opcode)| opcode == expected),
                    "{name} {opt_level:?}: opcode 0x{expected:02x} missing from {}",
                    encode_hex(&bytes)
                );
            }
            if opt_level == OptLevel::O2
                && let Some(snapshot) = snapshot
            {
                insta::assert_snapshot!(snapshot, encode_hex(&bytes));
            }
        }
    }
}

#[test]
fn user_function_named_approve_coexists_with_the_approve_builtin() {
    let (_, ir) = lower_source_for(
        include_str!("../../../test-utils/tests/fixtures/frame_tx/approve_coexists.sol"),
        EvmVersion::Bogota,
    );

    assert!(ir.contains("evm_approve 0.i256 0.i256 3.i256"), "{ir}");
    assert!(ir.contains("approve_5f"), "{ir}");
}

const TRANSACTION_TRACE: &str =
    include_str!("../../../test-utils/tests/fixtures/frame_tx/transaction_trace.sol");

#[test]
fn transaction_trace_builtins_lower_with_the_first_argument_as_the_first_operand() {
    let (module, ir) = lower_source_for(TRANSACTION_TRACE, trace_target());

    // `param` and `index` are the first operands, the top of the stack.
    assert!(ir.contains("evm_tx_trace 7.i256 9.i256"), "{ir}");
    assert!(
        ir.contains("evm_event_data_copy 1.i256 2.i256 3.i256 4.i256"),
        "{ir}"
    );

    // The pushes run from the last operand to the first, so the first operand is
    // on top when the opcode runs.
    let bytes = compile_section_bytes(module, OptLevel::O0, "runtime");
    for (sequence, name) in [
        (&[OP_PUSH1, 9, OP_PUSH1, 7, OP_TXTRACE][..], "TXTRACE"),
        (
            &[
                OP_PUSH1,
                4,
                OP_PUSH1,
                3,
                OP_PUSH1,
                2,
                OP_PUSH1,
                1,
                OP_EVENTDATACOPY,
            ][..],
            "EVENTDATACOPY",
        ),
    ] {
        assert!(
            opcode_offsets(&bytes).any(|(offset, _)| bytes[offset..].starts_with(sequence)),
            "{name} sequence {sequence:02x?} missing from {bytes:02x?}"
        );
    }
}

fn trace_target() -> EvmTarget {
    "bogota+7906".parse().unwrap()
}

#[test]
fn transaction_trace_wrappers_lower_to_bogota_instructions() {
    let (module, ir) = lower_source_for(
        include_str!("../../../test-utils/tests/fixtures/frame_tx/trace_wrappers.sol"),
        trace_target(),
    );

    assert!(ir.contains("evm_tx_trace "), "{ir}");
    assert!(ir.contains("evm_event_data_copy "), "{ir}");
    let bytes = compile_section_bytes(module, OptLevel::O0, "runtime");
    for (opcode, name) in [(OP_TXTRACE, "TXTRACE"), (OP_EVENTDATACOPY, "EVENTDATACOPY")] {
        assert!(
            opcode_offsets(&bytes).any(|(_, actual)| actual == opcode),
            "{name} (0x{opcode:02x}) missing from {bytes:02x?}"
        );
    }
}

const DEVNET_CONTRACTS: [(&str, &str); 3] = [
    (
        "lean_account",
        include_str!("../fixtures/frame_tx/devnet/lean_account.sol"),
    ),
    (
        "lean_migrator",
        include_str!("../fixtures/frame_tx/devnet/lean_migrator.sol"),
    ),
    (
        "paymaster",
        include_str!("../fixtures/frame_tx/devnet/paymaster.sol"),
    ),
];

#[test]
fn draft_instructions_require_their_target() {
    let (_, migrator) = DEVNET_CONTRACTS[1];
    let (module, ir) = lower_source_target(migrator, true, EvmVersion::Bogota);
    assert_block_terminator(&ir, "evm_set_self_delegate ");
    let bytes = compile_section_bytes(module, OptLevel::O0, "runtime");
    assert!(
        opcode_offsets(&bytes).any(|(_, opcode)| opcode == OP_SETSELFDELEGATE),
        "{bytes:02x?}"
    );

    for (source, file_urls, fork, expected) in [
        (FRAME_VALIDATOR, false, EvmVersion::Osaka, "requires bogota"),
        (
            TRANSACTION_TRACE,
            false,
            EvmVersion::Osaka,
            "`txtrace` requires bogota",
        ),
        (
            TRANSACTION_TRACE,
            false,
            EvmVersion::Bogota,
            "`txtrace` requires EIP-7906",
        ),
        (
            migrator,
            true,
            EvmVersion::Osaka,
            "`setselfdelegate` requires bogota",
        ),
        (
            migrator,
            true,
            EvmVersion::Amsterdam,
            "`setselfdelegate` requires bogota",
        ),
    ] {
        let error = try_lower_source_target(source, file_urls, fork)
            .err()
            .unwrap_or_else(|| panic!("expected {expected} at {fork:?}"));
        assert!(error.message().contains(expected), "{error}");
    }
}

#[test]
fn devnet_contracts_compile_to_bogota_bytecode() {
    for (label, source) in DEVNET_CONTRACTS {
        let (module, _) = lower_source_target(source, true, EvmVersion::Bogota);
        let artifacts = EvmCompile::new(module)
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap_or_else(|errors| panic!("{label} compilation failed: {errors:?}"));
        let [artifact] = artifacts.as_slice() else {
            panic!("{label}: expected one artifact");
        };
        for section in ["init", "runtime"] {
            assert!(
                artifact
                    .sections
                    .iter()
                    .any(|(name, data)| name.0.as_str() == section && !data.bytes.is_empty()),
                "{label}: missing or empty {section} bytecode"
            );
        }
    }
}
