pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;
import { frameModeVerify, frameModeDefault, frameModeProof, approveExecutionAndPayment, approveExecution, approvePayment } from std.eip8141;

// The revert data of the entry errors and the delivery of a Verdict, through
// the dispatcher. A frame instruction cannot run here (Osaka), so the contexts
// that read the frame (Verify) are exercised on an EVM with frame transactions.
// `SelfCall` reads only CALLER and ADDRESS, so its entry runs here: an ordinary
// call to a method that takes it reverts with NotSelfCall().
contract FrameEntry {
    // NotInFrame()
    // #[() -> revert(0x4c826f1c)]
    function notInFrame() public returns (uint256) {
        revertNotInFrame();
        return 0;
    }

    // WrongMode(1, 0): the frame was a DEFAULT frame.
    // #[() -> revert(0x7b44194a00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000)]
    function wrongModeDefault() public returns (uint256) {
        revertWrongMode(frameModeVerify(), frameModeDefault());
        return 0;
    }

    // WrongMode(1, 3): the frame was a PROOF frame.
    // #[() -> revert(0x7b44194a00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000003)]
    function wrongModeProof() public returns (uint256) {
        revertWrongMode(frameModeVerify(), frameModeProof());
        return 0;
    }

    // ShapeMismatch()
    // #[() -> revert(0x76481519)]
    function shapeMismatch() public returns (uint256) {
        revertShapeMismatch();
        return 0;
    }

    // Rejected(3, 0): both scopes requested, nothing granted.
    // #[() -> revert(0x5303d32700000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000)]
    function rejectedBothNone() public returns (uint256) {
        revertRejected(approveExecutionAndPayment(), 0);
        return 0;
    }

    // Rejected(2, 1): execution requested, only payment granted.
    // #[() -> revert(0x5303d32700000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001)]
    function rejectedExecutionPayment() public returns (uint256) {
        revertRejected(approveExecution(), approvePayment());
        return 0;
    }

    // NotSelfCall()
    // #[() -> revert(0xec7cdc0a)]
    function notSelfCall() public returns (uint256) {
        revertNotSelfCall();
        return 0;
    }

    // VerdictFailed()
    // #[() -> revert(0xc641ef0f)]
    function verdictFailed() public returns (uint256) {
        revertVerdictFailed();
        return 0;
    }

    // A method that takes a SelfCall context: it is not in the ABI signature,
    // and an ordinary call stops at the entry check.
    // #[() -> revert(0xec7cdc0a)]
    function selfOnly(s: SelfCall) public returns (uint256) {
        return 1;
    }

    // The same with an ABI parameter after the context: `selfOnlyWith(uint256)`.
    // #[(5) -> revert(0xec7cdc0a)]
    function selfOnlyWith(s: SelfCall, x: uint256) public returns (uint256) {
        return x;
    }

    // A Verdict is delivered by the dispatcher: STOP when it holds, otherwise
    // revert VerdictFailed().
    // #[(1) -> ()]
    // #[(2) -> revert(0xc641ef0f)]
    function isOne(x: uint256) public returns (Verdict) {
        return holds(x == uint256(1));
    }
}
