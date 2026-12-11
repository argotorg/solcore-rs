pragma solcore;

import * from std;

export {
    txParamType,
    txParamNonce,
    txParamSender,
    txParamMaxPriorityFeePerGas,
    txParamMaxFee,
    txParamBlobCount,
    txParamSigHash,
    txParamFrameCount,
    txParamCurrentFrameIndex,
    txParamStateGasLeft,
    frameParamResolvedTarget,
    frameParamExecutionGasLimit,
    frameParamMode,
    frameParamFlags,
    frameParamDataLength,
    frameParamStatus,
    frameParamAllowedScope,
    frameParamAtomicBatch,
    frameParamValue,
    frameParamStateGasLimit,
    frameParamExecutionGasUsed,
    frameParamStateGasUsed,
    approvePayment,
    approveExecution,
    approveExecutionAndPayment,
    frameModeDefault,
    frameModeVerify,
    frameModeSender,
    frameModeProof,
    entryPoint,
    secp256k1Verifier,
    p256Verifier,
    leanSphincsVerifier,
    secp256k1ProofLength,
    p256ProofLength,
    leanSphincsProofLength
};

// --- EIP-8141 (frame transactions) ---
// https://eips.ethereum.org/EIPS/eip-8141
//
// These selectors follow the draft proposal. Verifier addresses are provisional.
// The instructions require EIP-8141, enabled by default at Bogota.
//
// The language has no module-level constants, so every named constant is a
// function without arguments.

// --- TXPARAM identifiers ---
function txParamType() returns (word) {
    return 0x00;
}
function txParamNonce() returns (word) {
    return 0x01;
}
function txParamSender() returns (word) {
    return 0x02;
}
function txParamMaxPriorityFeePerGas() returns (word) {
    return 0x03;
}
function txParamMaxFee() returns (word) {
    return 0x04;
}
function txParamBlobCount() returns (word) {
    return 0x07;
}
function txParamSigHash() returns (word) {
    return 0x08;
}
function txParamFrameCount() returns (word) {
    return 0x09;
}
function txParamCurrentFrameIndex() returns (word) {
    return 0x0a;
}
function txParamStateGasLeft() returns (word) {
    return 0x0b;
}

// --- FRAMEPARAM identifiers ---
function frameParamResolvedTarget() returns (word) {
    return 0x00;
}
function frameParamExecutionGasLimit() returns (word) {
    return 0x01;
}
function frameParamMode() returns (word) {
    return 0x02;
}
function frameParamFlags() returns (word) {
    return 0x03;
}
function frameParamDataLength() returns (word) {
    return 0x04;
}
function frameParamStatus() returns (word) {
    return 0x05;
}
function frameParamAllowedScope() returns (word) {
    return 0x06;
}
function frameParamAtomicBatch() returns (word) {
    return 0x07;
}
function frameParamValue() returns (word) {
    return 0x08;
}
function frameParamStateGasLimit() returns (word) {
    return 0x09;
}
function frameParamExecutionGasUsed() returns (word) {
    return 0x0a;
}
function frameParamStateGasUsed() returns (word) {
    return 0x0b;
}

// --- APPROVE scopes (bitmask) ---
function approvePayment() returns (word) {
    return 1;
}
function approveExecution() returns (word) {
    return 2;
}
function approveExecutionAndPayment() returns (word) {
    return 3;
}

// --- Frame modes ---
function frameModeDefault() returns (word) {
    return 0;
}
function frameModeVerify() returns (word) {
    return 1;
}
function frameModeSender() returns (word) {
    return 2;
}
function frameModeProof() returns (word) {
    return 3;
}

// --- Addresses ---
// ENTRY_POINT.
function entryPoint() returns (address) {
    return address(0xaa);
}
// SECP256K1_VERIFIER (provisional).
function secp256k1Verifier() returns (address) {
    return address(0x81a1);
}
// P256_VERIFIER (provisional).
function p256Verifier() returns (address) {
    return address(0x81a2);
}
// LEANSPHINCS_VERIFIER (provisional).
function leanSphincsVerifier() returns (address) {
    return address(0x81a3);
}

// --- Verifier proof lengths ---
function secp256k1ProofLength() returns (uint256) {
    return 65;
}
function p256ProofLength() returns (uint256) {
    return 128;
}
function leanSphincsProofLength() returns (uint256) {
    return 7740;
}
