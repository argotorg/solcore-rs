pragma solcore;

import * from std;
import { txparam, frameparam, framedataload, hasclaim, caller, keccak256, mstore, address as currentAddress } from std.opcodes;
import {
    txParamSender,
    txParamMaxFee,
    txParamSigHash,
    txParamFrameCount,
    txParamCurrentFrameIndex,
    frameParamResolvedTarget,
    frameParamMode,
    frameParamAllowedScope,
    frameParamValue,
    frameModeDefault,
    frameModeVerify,
    frameModeSender,
    frameModeProof,
    entryPoint,
    approvePayment,
    approveExecution,
    approveExecutionAndPayment,
    secp256k1Verifier,
    p256Verifier,
    leanSphincsVerifier,
    secp256k1ProofLength,
    p256ProofLength,
    leanSphincsProofLength
} from std.eip8141;
import * from std.delivery;

// The typed layer over the raw frame transaction instructions (EIP-8141).
//
// Dispatch supplies Verify<s> after checking the entry point, mode and shape.
// TxView operations check its seal before reading frame data. A zero Verify
// reverts with NotInFrame(). Grant delivery checks entry and reads the scope
// from the executing frame. Dispatch supplies SelfCall after checking the
// caller is the account. Calldata supplies neither context. An uninitialised
// SelfCall local is possible, so holding it alone does not establish the caller.
export {
    Msg(*),
    Claim,
    claimVerifier,
    claimKey,
    claimMsg,
    Secp256k1,
    P256,
    LeanSphincs,
    SphincsKey(*),
    P256Key(*),
    p256KeyFromPoint,
    Verifier,
    claimOf,
    TxView,
    proves,
    Verify,
    SelfCall,
    enterVerify,
    enterSelf,
    inVerifyFrame,
    Slot,
    Shape,
    RequestedScope,
    Exec,
    Pay,
    ExecPay,
    Proofs,
    This,
    Payer,
    Body,
    Then,
    Whole,
    Either,
    SelfPaid,
    Sponsored,
    SelfOrSponsored,
    shapeViolation,
    shapeRule,
    noMatch
};

// --- Claims ---

// The message of a claim. Zero cannot stand for the signature hash.
enum Msg {
    SigHash,
    Explicit(bytes32)
}

// A claim: (verifier address, key word, message). Its constructor is not
// exported, so a claim can only be made from a verifier type (`claimOf`).
enum Claim {
    Claim(address, bytes32, Msg)
}

function claimVerifier(c: Claim) returns (address) {
    match (c) {
        case Claim(v, _, _) {
            return v;
        }
    }
}

function claimKey(c: Claim) returns (bytes32) {
    match (c) {
        case Claim(_, k, _) {
            return k;
        }
    }
}

function claimMsg(c: Claim) returns (Msg) {
    match (c) {
        case Claim(_, _, m) {
            return m;
        }
    }
}

// --- Verifiers and keys ---

enum Secp256k1 {}
enum P256 {}
enum LeanSphincs {}

enum SphincsKey {
    SphincsKey(bytes32)
}

// A P-256 key, as the low 20 bytes of keccak256(qx ++ qy).
enum P256Key {
    P256Key(address)
}

function addressMask() returns (word) {
    return 0xffffffffffffffffffffffffffffffffffffffff;
}

function p256KeyFromPoint(qx: bytes32, qy: bytes32) returns (P256Key) {
    mstore(0, Typedef.rep(qx));
    mstore(32, Typedef.rep(qy));
    let h: word = keccak256(0, 64);
    return P256Key(address(h & addressMask()));
}

// A verifier type fixes its address, the type of its keys and its proof length.
trait Verifier<v, k> {
    function verifierAddress(p: Proxy<v>) returns (address);
    function keyWord(p: Proxy<v>, key: k) returns (bytes32);
    function proofLength(p: Proxy<v>) returns (uint256);
}

impl Verifier<Secp256k1, address> {
    function verifierAddress(p: Proxy<Secp256k1>) returns (address) {
        return secp256k1Verifier();
    }
    function keyWord(p: Proxy<Secp256k1>, key: address) returns (bytes32) {
        return bytes32(Typedef.rep(key));
    }
    function proofLength(p: Proxy<Secp256k1>) returns (uint256) {
        return secp256k1ProofLength();
    }
}

impl Verifier<P256, P256Key> {
    function verifierAddress(p: Proxy<P256>) returns (address) {
        return p256Verifier();
    }
    function keyWord(p: Proxy<P256>, key: P256Key) returns (bytes32) {
        match (key) {
            case P256Key(a) {
                return bytes32(Typedef.rep(a));
            }
        }
    }
    function proofLength(p: Proxy<P256>) returns (uint256) {
        return p256ProofLength();
    }
}

impl Verifier<LeanSphincs, SphincsKey> {
    function verifierAddress(p: Proxy<LeanSphincs>) returns (address) {
        return leanSphincsVerifier();
    }
    function keyWord(p: Proxy<LeanSphincs>, key: SphincsKey) returns (bytes32) {
        match (key) {
            case SphincsKey(w) {
                return w;
            }
        }
    }
    function proofLength(p: Proxy<LeanSphincs>) returns (uint256) {
        return leanSphincsProofLength();
    }
}

// The claim that `key` authorized `m` under verifier `v`.
function claimOf<v, k>(p: Proxy<v>, key: k, m: Msg) returns (Claim) where v: Verifier<k> {
    return Claim(Verifier.verifierAddress(p), Verifier.keyWord(p, key), m);
}

// --- What validation may read ---

// The transaction as validation sees it. A class over the context type, so a
// test can give its own instance.
trait TxView<c> {
    function sigHash(ctx: c) returns (bytes32);
    function sender(ctx: c) returns (address);
    function maxFee(ctx: c) returns (uint256);
    function frameCount(ctx: c) returns (uint256);
    function current(ctx: c) returns (uint256);
    function frameMode(ctx: c, i: uint256) returns (word);
    function frameTarget(ctx: c, i: uint256) returns (address);
    function frameScope(ctx: c, i: uint256) returns (word);
    function frameValue(ctx: c, i: uint256) returns (uint256);
    function frameWord(ctx: c, i: uint256, offset: uint256) returns (word);
    function thisAddress(ctx: c) returns (address);
    function hasClaim(ctx: c, claim: Claim) returns (bool);
}

// Whether the transaction proves that `key` authorized `m` under verifier `v`.
function proves<c, v, k>(ctx: c, p: Proxy<v>, key: k, m: Msg) returns (bool) where c: TxView, v: Verifier<k> {
    return TxView.hasClaim(ctx, claimOf(p, key, m));
}

// --- Contexts ---

// A VERIFY frame whose transaction matches the shape s.
// The seal is 1 when made by enterVerify. The zero value fails the seal check.
enum Verify<s> {
    Verify(word)
}

// A call from the account itself.
enum SelfCall {
    SelfCall
}

impl TxView<Frame> {
    function sigHash(ctx: Frame) returns (bytes32) {
        return bytes32(txparam(txParamSigHash()));
    }
    function sender(ctx: Frame) returns (address) {
        return address(txparam(txParamSender()));
    }
    function maxFee(ctx: Frame) returns (uint256) {
        return uint256(txparam(txParamMaxFee()));
    }
    function frameCount(ctx: Frame) returns (uint256) {
        return uint256(txparam(txParamFrameCount()));
    }

    function current(ctx: Frame) returns (uint256) {
        return uint256(txparam(txParamCurrentFrameIndex()));
    }

    function frameMode(ctx: Frame, i: uint256) returns (word) {
        return frameparam(Typedef.rep(i), frameParamMode());
    }
    function frameTarget(ctx: Frame, i: uint256) returns (address) {
        return address(frameparam(Typedef.rep(i), frameParamResolvedTarget()));
    }
    function frameScope(ctx: Frame, i: uint256) returns (word) {
        return frameparam(Typedef.rep(i), frameParamAllowedScope());
    }
    function frameValue(ctx: Frame, i: uint256) returns (uint256) {
        return uint256(frameparam(Typedef.rep(i), frameParamValue()));
    }

    function frameWord(ctx: Frame, i: uint256, offset: uint256) returns (word) {
        return framedataload(Typedef.rep(offset), Typedef.rep(i));
    }
    function thisAddress(ctx: Frame) returns (address) {
        return address(currentAddress());
    }

    function hasClaim(ctx: Frame, claim: Claim) returns (bool) {
        match (claim) {
            case Claim(verifier, key, m) {
                return tobool(hasclaim(Typedef.rep(verifier), Typedef.rep(key), messageWord(m)));
            }
        }
    }
}

// The word a claim's message stands for in HASCLAIM: the signature hash, or
// the explicit word.
function messageWord(m: Msg) returns (word) {
    match (m) {
        case Msg.SigHash {
            return txparam(txParamSigHash());
        }
        case Msg.Explicit(w) {
            return Typedef.rep(w);
        }
    }
}

// --- Entering a context ---

// Makes the VERIFY context for shape `s`. Checks, in this order, each failing
// check reverting with its own data: the caller is the protocol's entry point
// (so no frame instruction is reached outside a frame transaction), the
// current frame is a VERIFY frame, and the frame list matches `s`. A shape
// that is not well formed does not compile.
function enterVerify<s>(p: Proxy<s>) returns (Verify<s>) where s: Shape {
    // One comptime binding per rule of the shape: when the shape breaks a rule,
    // evaluating that binding panics at compile time, and the compiler reports
    // the binding by name. The first rule broken is the only one that fails.
    let violation: comptime<word> = Shape.violation(@s);
    let shape_error_0x5301_proof_frames_come_first_then_validation_frames_then_actions: comptime<word> = shapeRule(violation, unorderedPhases());
    let shape_error_0x5302_the_handlers_own_frame_is_named_exactly_once: comptime<word> = shapeRule(violation, wrongHandlerCount());
    let shape_error_0x5303_a_scope_is_approved_twice: comptime<word> = shapeRule(violation, repeatedApproval());
    let shape_error_0x5304_payment_is_approved_before_execution: comptime<word> = shapeRule(violation, paymentBeforeExecution());
    let shape_error_0x5305_the_frames_do_not_approve_both_execution_and_payment: comptime<word> = shapeRule(violation, incompleteApproval());
    verifyFrameIndex();
    if (!Shape.matches(p, Frame)) {
        revertShapeMismatch();
    }
    return Verify(1);
}

// Makes the context of a call from the account itself.
function enterSelf() returns (SelfCall) {
    if (caller() != currentAddress()) {
        revertNotSelfCall();
    }
    return SelfCall;
}

// Check the entry-point caller before reading any frame instruction.
function inVerifyFrame() returns (bool) {
    if (caller() != Typedef.rep(entryPoint())) {
        return false;
    }
    let i: word = txparam(txParamCurrentFrameIndex());
    return frameparam(i, frameParamMode()) == frameModeVerify();
}

// --- Shapes ---

function proofPhase() returns (word) {
    return 0;
}

function validationPhase() returns (word) {
    return 1;
}

function actionPhase() returns (word) {
    return 2;
}

// The scopes a VERIFY frame can request.
enum Exec {}
enum Pay {}
enum ExecPay {}

trait RequestedScope<r> {
    function scope(p: Proxy<r>) returns (word);
}

impl RequestedScope<Exec> {
    function scope(p: Proxy<Exec>) returns (word) {
        return approveExecution();
    }
}

impl RequestedScope<Pay> {
    function scope(p: Proxy<Pay>) returns (word) {
        return approvePayment();
    }
}

impl RequestedScope<ExecPay> {
    function scope(p: Proxy<ExecPay>) returns (word) {
        return approveExecutionAndPayment();
    }
}

// The failure of `take`: no frame index reaches 2^256 - 1 (a transaction has
// at most 64 frames).
function noMatch() returns (uint256) {
    return uint256(~0);
}

// One kind of run of frames in a shape. The constants describe the slot for
// the well-formedness rules (phase 0 proofs, 1 validation, 2 actions); `take`
// consumes the frames from position `at` and returns the position after them,
// or `noMatch()`.
trait Slot<t> {
    function phaseMin(p: Proxy<t>) returns (word);
    function phaseMax(p: Proxy<t>) returns (word);
    function ordered(p: Proxy<t>) returns (word);
    function thisCount(p: Proxy<t>) returns (word);
    function approves(p: Proxy<t>) returns (word);
    function doubleApproval(p: Proxy<t>) returns (word);
    function payBeforeExec(p: Proxy<t>) returns (word);
    function take<c>(p: Proxy<t>, ctx: c, at: uint256) returns (uint256) where c: TxView;
}

// A shape: a set of frame lists with the position of the handler's own frame.
trait Shape<s> {
    // 0 when the shape is well formed; otherwise the code of the first rule it
    // breaks.
    function violation(p: Proxy<s>) returns (word);
    function matches<c>(p: Proxy<s>, ctx: c) returns (bool) where c: TxView;
}

// Any number of proof frames.
enum Proofs {}
// The handler's own VERIFY frame, asking for the scope `r`.
enum This<r> {}
// Another VERIFY frame that approves payment.
enum Payer {}
// Any number of SENDER or DEFAULT frames.
enum Body {}
// `a`, then `b` from where `a` stopped.
enum Then<a, b> {}
// The slot sequence `t` consumes the whole frame list.
enum Whole<t> {}
// A union of whole frame lists.
enum Either<a, b> {}

impl Slot<Proofs> {
    function phaseMin(p: Proxy<Proofs>) returns (word) {
        return proofPhase();
    }
    function phaseMax(p: Proxy<Proofs>) returns (word) {
        return proofPhase();
    }
    function ordered(p: Proxy<Proofs>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function doubleApproval(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function take<c>(p: Proxy<Proofs>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        return skipModes(ctx, at, frameModeProof(), frameModeProof());
    }
}

impl<r> Slot<This<r>> where r: RequestedScope {
    function phaseMin(p: Proxy<This<r>>) returns (word) {
        return validationPhase();
    }
    function phaseMax(p: Proxy<This<r>>) returns (word) {
        return validationPhase();
    }
    function ordered(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function approves(p: Proxy<This<r>>) returns (word) {
        return RequestedScope.scope(@r);
    }
    function doubleApproval(p: Proxy<This<r>>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<This<r>>) returns (word) {
        if (RequestedScope.scope(@r) == approvePayment()) {
            return 1;
        }
        return 0;
    }
    function take<c>(p: Proxy<This<r>>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        if (frameExists(ctx, at)) {
            if (isCurrentFrame(ctx, at)) {
                if (frameIsOwn(ctx, at)) {
                    if (verifyFrameAsks(ctx, at, RequestedScope.scope(@r))) {
                        return nextFrame(at);
                    }
                }
            }
        }
        return noMatch();
    }
}

impl Slot<Payer> {
    function phaseMin(p: Proxy<Payer>) returns (word) {
        return validationPhase();
    }
    function phaseMax(p: Proxy<Payer>) returns (word) {
        return validationPhase();
    }
    function ordered(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Payer>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Payer>) returns (word) {
        return approvePayment();
    }
    function doubleApproval(p: Proxy<Payer>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function take<c>(p: Proxy<Payer>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        if (frameExists(ctx, at)) {
            if (!isCurrentFrame(ctx, at)) {
                if (verifyFrameAsks(ctx, at, approvePayment())) {
                    return nextFrame(at);
                }
            }
        }
        return noMatch();
    }
}

impl Slot<Body> {
    function phaseMin(p: Proxy<Body>) returns (word) {
        return actionPhase();
    }
    function phaseMax(p: Proxy<Body>) returns (word) {
        return actionPhase();
    }
    function ordered(p: Proxy<Body>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function doubleApproval(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function take<c>(p: Proxy<Body>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        return skipModes(ctx, at, frameModeDefault(), frameModeSender());
    }
}

impl<a, b> Slot<Then<a, b>> where a: Slot, b: Slot {
    function phaseMin(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.phaseMin(@a);
    }
    function phaseMax(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.phaseMax(@b);
    }
    function ordered(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.ordered(@a) == 1) {
            if (Slot.ordered(@b) == 1) {
                if (Slot.phaseMax(@a) <= Slot.phaseMin(@b)) {
                    return 1;
                }
            }
        }
        return 0;
    }
    function thisCount(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.thisCount(@a) + Slot.thisCount(@b);
    }
    function approves(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.approves(@a) | Slot.approves(@b);
    }
    function doubleApproval(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.doubleApproval(@a) == 1) {
            return 1;
        }
        if (Slot.doubleApproval(@b) == 1) {
            return 1;
        }
        if ((Slot.approves(@a) & Slot.approves(@b)) != 0) {
            return 1;
        }
        return 0;
    }
    function payBeforeExec(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.payBeforeExec(@a) == 1) {
            return 1;
        }
        if (Slot.payBeforeExec(@b) == 1) {
            if ((Slot.approves(@a) & approveExecution()) == 0) {
                return 1;
            }
        }
        return 0;
    }
    function take<c>(p: Proxy<Then<a, b>>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        let m: uint256 = Slot.take(@a, ctx, at);
        if (m == noMatch()) {
            return noMatch();
        }
        return Slot.take(@b, ctx, m);
    }
}

// Small functions keep the frames of the Yul path shallow.

function frameExists<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return Typedef.rep(at) < Typedef.rep(TxView.frameCount(ctx));
}

function isCurrentFrame<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return Typedef.rep(at) == Typedef.rep(TxView.current(ctx));
}

function frameIsOwn<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return TxView.frameTarget(ctx, at) == TxView.thisAddress(ctx);
}

function nextFrame(at: uint256) returns (uint256) {
    return uint256(Typedef.rep(at) + 1);
}

function verifyFrameAsks<c>(ctx: c, at: uint256, scope: word) returns (bool) where c: TxView {
    if (TxView.frameMode(ctx, at) == frameModeVerify()) {
        return TxView.frameScope(ctx, at) == scope;
    }
    return false;
}

// Consumes frames from `at` while their mode is `a` or `b` (PROOF twice, or
// DEFAULT and SENDER). The test `at < frameCount` precedes each read, since
// FRAMEPARAM of a missing frame halts. Never fails.
function skipModes<c>(ctx: c, at: uint256, a: word, b: word) returns (uint256) where c: TxView {
    let j: uint256 = at;
    let go: bool = true;
    for (; go;) {
        go = false;
        if (frameExists(ctx, j)) {
            if (frameModeIs(ctx, j, a, b)) {
                j = nextFrame(j);
                go = true;
            }
        }
    }
    return j;
}

function frameModeIs<c>(ctx: c, at: uint256, a: word, b: word) returns (bool) where c: TxView {
    let m: word = TxView.frameMode(ctx, at);
    return m == a || m == b;
}

function unorderedPhases() returns (word) {
    return 0x5301;
}

function wrongHandlerCount() returns (word) {
    return 0x5302;
}

function repeatedApproval() returns (word) {
    return 0x5303;
}

function paymentBeforeExecution() returns (word) {
    return 0x5304;
}

function incompleteApproval() returns (word) {
    return 0x5305;
}

// The first shape violation in check order, or 0 for a valid shape.
function shapeViolation(ordered: word, thisCount: word, approves: word, double: word, payFirst: word) returns (word) {
    if (ordered == 0) {
        return unorderedPhases();
    }
    if (thisCount != 1) {
        return wrongHandlerCount();
    }
    if (double != 0) {
        return repeatedApproval();
    }
    if (payFirst != 0) {
        return paymentBeforeExecution();
    }
    if (approves != approveExecutionAndPayment()) {
        return incompleteApproval();
    }
    return 0;
}

// 1 unless `violation` is `code`, which panics. In a `comptime` binding the
// panic stops compilation.
function shapeRule(violation: word, code: word) returns (word) {
    if (violation == code) {
        panic(code);
    }
    return 1;
}

impl<t> Shape<Whole<t>> where t: Slot {
    function violation(p: Proxy<Whole<t>>) returns (word) {
        return shapeViolation(Slot.ordered(@t), Slot.thisCount(@t), Slot.approves(@t), Slot.doubleApproval(@t), Slot.payBeforeExec(@t));
    }
    function matches<c>(p: Proxy<Whole<t>>, ctx: c) returns (bool) where c: TxView {
        return Slot.take(@t, ctx, uint256(0)) == TxView.frameCount(ctx);
    }
}

impl<a, b> Shape<Either<a, b>> where a: Shape, b: Shape {
    function violation(p: Proxy<Either<a, b>>) returns (word) {
        let x: word = Shape.violation(@a);
        if (x != 0) {
            return x;
        }
        return Shape.violation(@b);
    }
    function matches<c>(p: Proxy<Either<a, b>>, ctx: c) returns (bool) where c: TxView {
        if (Shape.matches(@a, ctx)) {
            return true;
        }
        return Shape.matches(@b, ctx);
    }
}

// The standard shapes. Each corresponds to a prefix the public mempool
// recognizes ("self_verify", "only_verify, pay"), preceded by any number of
// proof frames and followed by actions. These shapes consume the entire
// frame list and refuse transactions with EIP-7906 ASSERT frames.
type SelfPaid = Whole<Then<Proofs, Then<This<ExecPay>, Body>>>;
type Sponsored = Whole<Then<Proofs, Then<This<Exec>, Then<Payer, Body>>>>;
type SelfOrSponsored = Either<SelfPaid, Sponsored>;

enum Frame {
    Frame
}

// Opens a context. An uninitialised Verify reverts with NotInFrame().
function frameOf<s>(v: Verify<s>) returns (Frame) {
    match (v) {
        case Verify(seal) {
            if (seal == 0) {
                revertNotInFrame();
            }
        }
    }
    return Frame;
}

impl<s> TxView<Verify<s>> {
    function sigHash(ctx: Verify<s>) returns (bytes32) {
        return TxView.sigHash(frameOf(ctx));
    }
    function sender(ctx: Verify<s>) returns (address) {
        return TxView.sender(frameOf(ctx));
    }
    function maxFee(ctx: Verify<s>) returns (uint256) {
        return TxView.maxFee(frameOf(ctx));
    }
    function frameCount(ctx: Verify<s>) returns (uint256) {
        return TxView.frameCount(frameOf(ctx));
    }
    function current(ctx: Verify<s>) returns (uint256) {
        return TxView.current(frameOf(ctx));
    }
    function frameMode(ctx: Verify<s>, i: uint256) returns (word) {
        return TxView.frameMode(frameOf(ctx), i);
    }
    function frameTarget(ctx: Verify<s>, i: uint256) returns (address) {
        return TxView.frameTarget(frameOf(ctx), i);
    }
    function frameScope(ctx: Verify<s>, i: uint256) returns (word) {
        return TxView.frameScope(frameOf(ctx), i);
    }
    function frameValue(ctx: Verify<s>, i: uint256) returns (uint256) {
        return TxView.frameValue(frameOf(ctx), i);
    }
    function frameWord(ctx: Verify<s>, i: uint256, offset: uint256) returns (word) {
        return TxView.frameWord(frameOf(ctx), i, offset);
    }
    function thisAddress(ctx: Verify<s>) returns (address) {
        return TxView.thisAddress(frameOf(ctx));
    }
    function hasClaim(ctx: Verify<s>, claim: Claim) returns (bool) {
        return TxView.hasClaim(frameOf(ctx), claim);
    }
}

impl<s> EntryContext<Verify<s>> where s: Shape {
    function enter(p: Proxy<Verify<s>>) returns (Verify<s>) {
        return enterVerify(@s);
    }
}

impl EntryContext<SelfCall> {
    function enter(p: Proxy<SelfCall>) returns (SelfCall) {
        return enterSelf();
    }
}

impl<s> GrantContext<Verify<s>> {}

impl<s, rest> GrantContext<(Verify<s>, rest)> {}
