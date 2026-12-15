pragma solcore;
pragma no-coverage-condition Deliver;

import * from std;
import { Deliver } from std.dispatch;
import {
    approveExecution,
    approvePayment,
    entryPoint,
    frameModeVerify,
    frameParamAllowedScope,
    frameParamMode,
    txParamCurrentFrameIndex
} from std.eip8141;
import { stop, mstore, revert_, caller, txparam, frameparam } from std.opcodes;

export {
    Grant(*),
    Verdict(*),
    GrantContext,
    grantNone,
    grantExecution,
    grantPayment,
    grantBoth,
    grantAllIf,
    grantExecutionIf,
    grantPaymentIf,
    scopeWord,
    grantFromScope,
    covers,
    approvedScope,
    holds,
    held,
    deliverGrant,
    deliverVerdict,
    verifyFrameIndex,
    revertNotInFrame,
    revertWrongMode,
    revertShapeMismatch,
    revertRejected,
    revertNotSelfCall,
    revertVerdictFailed
};

// --- Grants and verdicts of frame transactions (EIP-8141) ---
//
// A validation frame ends by approving a scope: execution, payment or both.
// `Grant` is the value a handler returns to say which scopes it is willing to
// approve; the dispatch library turns it into the instruction (see
// `deliverGrant`), so handler code never names a scope word.
//
// The dispatch library delivers these results through their Deliver instances.
// They have no ABI encoding or Generic representation.

// The approvals a validation gives: (execution, payment).
enum Grant {
    Grant(bool, bool)
}

function grantNone() returns (Grant) {
    return Grant(false, false);
}

function grantExecution() returns (Grant) {
    return Grant(true, false);
}

function grantPayment() returns (Grant) {
    return Grant(false, true);
}

function grantBoth() returns (Grant) {
    return Grant(true, true);
}

function grantAllIf(c: bool) returns (Grant) {
    return Grant(c, c);
}

function grantExecutionIf(c: bool) returns (Grant) {
    return Grant(c, false);
}

function grantPaymentIf(c: bool) returns (Grant) {
    return Grant(false, c);
}

// `&` is "both conditions" and `|` "either condition", per scope.
impl BitAnd<Grant> {
    function band(l: Grant, r: Grant) returns (Grant) {
        match (l) {
            case Grant(e1, p1) {
                match (r) {
                    case Grant(e2, p2) {
                        return Grant(e1 && e2, p1 && p2);
                    }
                }
            }
        }
    }
}

impl BitOr<Grant> {
    function bor(l: Grant, r: Grant) returns (Grant) {
        match (l) {
            case Grant(e1, p1) {
                match (r) {
                    case Grant(e2, p2) {
                        return Grant(e1 || e2, p1 || p2);
                    }
                }
            }
        }
    }
}

impl Eq<Grant> {
    function eq(x: Grant, y: Grant) returns (bool) {
        return scopeWord(x) == scopeWord(y);
    }
}

// The scope word of a grant: payment 1, execution 2.
function scopeWord(g: Grant) returns (word) {
    match (g) {
        case Grant(e, p) {
            return frombool(e) * approveExecution() + frombool(p) * approvePayment();
        }
    }
}

// The grant of a scope word: bit 1 is execution, bit 0 payment. Higher bits
// are ignored (FRAMEPARAM 0x06 never sets them).
function grantFromScope(w: word) returns (Grant) {
    return Grant(tobool(w & approveExecution()), tobool(w & approvePayment()));
}

// Whether `g` holds every scope of `r`.
function covers(g: Grant, r: Grant) returns (bool) {
    return (scopeWord(r) & ~scopeWord(g)) == 0;
}

// The scope APPROVE takes for a frame that requested `requested`, or 0 when
// the frame must be rejected: the request is empty or asks for a scope that
// the grant does not hold.
function approvedScope(requested: word, g: Grant) returns (word) {
    if (requested != 0) {
        if ((requested & ~scopeWord(g)) == 0) {
            return requested;
        }
    }
    return 0;
}

// The result of an assertion or a contract verifier: STOP when it holds,
// REVERT when it does not.
enum Verdict {
    Verdict(bool)
}

function holds(c: bool) returns (Verdict) {
    return Verdict(c);
}

function held(v: Verdict) returns (bool) {
    match (v) {
        case Verdict(c) {
            return c;
        }
    }
}

impl BitAnd<Verdict> {
    function band(l: Verdict, r: Verdict) returns (Verdict) {
        return Verdict(held(l) && held(r));
    }
}

impl Eq<Verdict> {
    function eq(x: Verdict, y: Verdict) returns (bool) {
        return frombool(held(x)) == frombool(held(y));
    }
}

// Identifies argument types that dispatch may use for Grant methods.
trait GrantContext<args> {}

// Checks the entry point before executing any frame instruction.
function verifyFrameIndex() returns (word) {
    if (caller() != Typedef.rep(entryPoint())) {
        revertNotInFrame();
    }
    let i: word = txparam(txParamCurrentFrameIndex());
    let m: word = frameparam(i, frameParamMode());
    if (m != frameModeVerify()) {
        revertWrongMode(frameModeVerify(), m);
    }
    return i;
}

// Checks the VERIFY entry and approves exactly the frame's requested scope if
// the scope is nonzero and the grant covers it. APPROVE ends the call.
function deliverGrant(g: Grant) returns (()) {
    let i: word = verifyFrameIndex();
    let requested: word = frameparam(i, frameParamAllowedScope());
    let s: word = approvedScope(requested, g);
    if (s != 0) {
        assembly {
            approve(0, 0, s)
        }
    }
    revertRejected(requested, scopeWord(g));
}

// Leaves a frame with a verdict: STOP when it holds, otherwise revert
// `VerdictFailed()`.
function deliverVerdict(v: Verdict) returns (()) {
    if (held(v)) {
        stop();
    }
    revertVerdictFailed();
}

// --- Entry errors ---
// Selectors are keccak256 of the signature; a two-word error is laid out as
// selector ++ word ++ word.

function revertWithTwoWords(selector: word, first: word, second: word) returns (()) {
    mstore(0, selector);
    mstore(32, first);
    mstore(64, second);
    revert_(28, 68);
}

// NotInFrame()
function revertNotInFrame() returns (()) {
    revertWithError(Error(0x4c826f1c));
}

// WrongMode(uint256,uint256)
function revertWrongMode(expected: word, actual: word) returns (()) {
    revertWithTwoWords(0x7b44194a, expected, actual);
}

// ShapeMismatch()
function revertShapeMismatch() returns (()) {
    revertWithError(Error(0x76481519));
}

// Rejected(uint256,uint256)
function revertRejected(requested: word, granted: word) returns (()) {
    revertWithTwoWords(0x5303d327, requested, granted);
}

// NotSelfCall()
function revertNotSelfCall() returns (()) {
    revertWithError(Error(0xec7cdc0a));
}

// VerdictFailed()
function revertVerdictFailed() returns (()) {
    revertWithError(Error(0xc641ef0f));
}

impl<args> Deliver<Grant, args> where args: GrantContext {
    function deliver(x: Grant, a: args) returns (()) {
        deliverGrant(x);
    }
}

impl<args> Deliver<Verdict, args> {
    function deliver(x: Verdict, a: args) returns (()) {
        deliverVerdict(x);
    }
}
