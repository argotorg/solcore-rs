// An account for an end-to-end run of compiler output in a frame transaction
// (EIP-8141, draft). Its key is fixed: the secp256k1 address of the private
// key 1. Building it needs the Sonatina backend with `--evm-version bogota`.
//
// `validate()` is for a VERIFY frame, which may not write storage. It reads
// the current frame's mode and the signature hash, and approves execution
// and payment when the secp256k1 verifier proved a claim for the key over the
// signature hash; otherwise it reverts with no data.
//
// `record()` is for a SENDER frame. It stores the frame count (TXPARAM) and
// the first word of its own frame data (FRAMEDATALOAD), so a run can read the
// effect back.
//
pragma solcore;

import * from std;
import * from std.dispatch;
import { txparam, frameparam, framedataload, hasclaim } from std.opcodes;
import {
    txParamCurrentFrameIndex,
    frameParamMode,
    frameModeVerify,
    secp256k1Verifier,
    txParamSigHash,
    approveExecutionAndPayment,
    txParamFrameCount
} from std.eip8141;

contract SolcoreFrameAccount {
    frames_seen: uint256;
    first_word: uint256;

    function validate() public returns (()) {
        let current: word = txparam(txParamCurrentFrameIndex());
        if (frameparam(current, frameParamMode()) == frameModeVerify()) {
            if (tobool(hasclaim(Typedef.rep(secp256k1Verifier()), 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf, txparam(txParamSigHash())))) {
                let scope: word = approveExecutionAndPayment();
                assembly {
                    approve(0, 0, scope)
                }
            }
        }
        assembly {
            revert(0, 0)
        }
    }

    function record() public returns (()) {
        frames_seen = uint256(txparam(txParamFrameCount()));
        let current: word = txparam(txParamCurrentFrameIndex());
        first_word = uint256(framedataload(0, current));
    }
}
