// Account fallback validates a LeanSphincs claim and delivers the VERIFY scope.
// LeanMigrator writes the key to slot 0 before installing this delegate.
pragma solcore;

import * from std;
import * from std.dispatch;
import { frameparam, txparam, hasclaim, revert_ } from std.opcodes;
import {
    txParamCurrentFrameIndex,
    frameParamAllowedScope,
    frameParamMode,
    frameModeVerify,
    leanSphincsVerifier,
    txParamSigHash,
    entryPoint
} from std.eip8141;

contract LeanAccount {
    key: bytes32;

    constructor(initialKey: bytes32) payable {
        key = initialKey;
    }

    fallback() payable {
        if (msgSender() == entryPoint()) {
            let current = txparam(txParamCurrentFrameIndex());
            if (frameparam(current, frameParamMode()) == frameModeVerify()) {
                if (hasclaim(Typedef.rep(leanSphincsVerifier()), Typedef.rep(key), txparam(txParamSigHash())) == 0) {
                    revert_(0, 0);
                }
                let scope = frameparam(current, frameParamAllowedScope());
                assembly {
                    approve(0, 0, scope)
                }
            }
        }
    }
}
