pragma solcore;
import * from std;
import { txparam, hasclaim } from std.opcodes;
import { txParamSigHash, secp256k1Verifier, approveExecutionAndPayment } from std.eip8141;

contract FrameValidator {
    key: bytes32;

    function validate() returns (word) {
        if (tobool(hasclaim(Typedef.rep(secp256k1Verifier()), Typedef.rep(key), txparam(txParamSigHash())))) {
            let scope: word = approveExecutionAndPayment();
            assembly {
                approve(0, 0, scope)
            }
        }
        assembly {
            revert(0, 0)
        }
        return 0;
    }

    function main() returns (word) {
        return validate();
    }
}
