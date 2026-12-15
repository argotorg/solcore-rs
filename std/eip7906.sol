pragma solcore;

export {
    frameModeAssert,
    txTraceBalanceCount,
    txTraceSlotCount,
    txTraceCodeCount,
    txTraceNonceCount,
    txTraceBalanceAddress,
    txTraceBalanceBefore,
    txTraceBalanceAfter,
    txTraceSlotAddress,
    txTraceSlotBefore,
    txTraceSlotAfter,
    txTraceSlotKey,
    txTraceCodeAddress,
    txTraceCodeHashBefore,
    txTraceCodeHashAfter,
    txTraceNonceAddress,
    txTraceNonceBefore,
    txTraceNonceAfter,
    txTraceEventCount,
    txTraceEventAddress,
    txTraceEventTopicCount,
    txTraceEventTopic0,
    txTraceEventTopic1,
    txTraceEventTopic2,
    txTraceEventTopic3,
    txTraceEventDataLength,
    txTraceMaxCost,
    txTracePayer
};

// --- EIP-7906 (transaction trace) ---
// https://eips.ethereum.org/EIPS/eip-7906
//
// The values below follow the draft and may change. The opcodes TXTRACE and
// EVENTDATACOPY build on frame transactions (EIP-8141), halt unless they run in
// an assertion frame, and require `--evm-version bogota+7906`.
//
// The language has no module-level constants, so every named constant is a
// function without arguments.

// --- Frame mode ---
// The `ASSERT` frame mode (EIP-7906), in which TXTRACE and EVENTDATACOPY run.
function frameModeAssert() returns (word) {
    return 4;
}

// --- TXTRACE parameters ---
// `txtrace(param, index)` reads the net change of the transaction so far:
// entries of changed balances, storage slots, code hashes and nonces, then the
// events. The count and payment parameters take index 0. The other parameters
// take the index of an entry, and halt when no such entry exists.

function txTraceBalanceCount() returns (word) {
    return 0x00;
}
function txTraceSlotCount() returns (word) {
    return 0x01;
}
function txTraceCodeCount() returns (word) {
    return 0x02;
}
function txTraceNonceCount() returns (word) {
    return 0x03;
}
function txTraceBalanceAddress() returns (word) {
    return 0x04;
}
function txTraceBalanceBefore() returns (word) {
    return 0x05;
}
function txTraceBalanceAfter() returns (word) {
    return 0x06;
}
function txTraceSlotAddress() returns (word) {
    return 0x07;
}
function txTraceSlotBefore() returns (word) {
    return 0x08;
}
function txTraceSlotAfter() returns (word) {
    return 0x09;
}
function txTraceSlotKey() returns (word) {
    return 0x0a;
}
function txTraceCodeAddress() returns (word) {
    return 0x0b;
}
function txTraceCodeHashBefore() returns (word) {
    return 0x0c;
}
function txTraceCodeHashAfter() returns (word) {
    return 0x0d;
}
function txTraceNonceAddress() returns (word) {
    return 0x0e;
}
function txTraceNonceBefore() returns (word) {
    return 0x0f;
}
function txTraceNonceAfter() returns (word) {
    return 0x10;
}
function txTraceEventCount() returns (word) {
    return 0x11;
}
function txTraceEventAddress() returns (word) {
    return 0x12;
}
function txTraceEventTopicCount() returns (word) {
    return 0x13;
}
function txTraceEventTopic0() returns (word) {
    return 0x14;
}
function txTraceEventTopic1() returns (word) {
    return 0x15;
}
function txTraceEventTopic2() returns (word) {
    return 0x16;
}
function txTraceEventTopic3() returns (word) {
    return 0x17;
}
function txTraceEventDataLength() returns (word) {
    return 0x18;
}
function txTraceMaxCost() returns (word) {
    return 0x19;
}
function txTracePayer() returns (word) {
    return 0x1a;
}
