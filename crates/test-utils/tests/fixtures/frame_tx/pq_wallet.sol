// An account with one leanSPHINCS claim key (keccak256 of the 36-byte public
// key). The dispatcher supplies `v` only in a VERIFY frame whose transaction
// matches SelfOrSponsored, and the Grant leaves the frame by APPROVE of
// exactly the requested scope. `rotate` runs only when the account calls
// itself. A call with empty call data is a plain transfer of ether: the
// payable fallback accepts any value, changes nothing and returns nothing.
// Empty call data in a VERIFY frame is the validation entry, as the
// conventional form of a VERIFY frame to an account: the fallback validates as
// `validate` does. Call data of one to three bytes and unknown selectors reach
// the same fallback and are refused as for a contract without one. Needs the
// Sonatina backend with --evm-version bogota, or the Yul backend through solc
// with verbatim.
pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

function ownerSigned<c>(tx: c, keyHash: SphincsKey) returns (bool) where c: TxView {
    return proves(tx, @LeanSphincs, keyHash, Msg.SigHash);
}

contract PqWallet {
    keyHash: bytes32;

    constructor(key: bytes32) {
        keyHash = key;
    }

    function validate(v: Verify<SelfOrSponsored>) public returns (Grant) {
        return grantAllIf(ownerSigned(v, SphincsKey(keyHash)));
    }

    function rotate(s: SelfCall, key: bytes32) public returns (()) {
        keyHash = key;
    }

    // Core Solidity has no receive handler yet (std/dispatch.sol), so the fallback
    // is payable and refuses what a non-payable fallback would refuse: any other
    // call data first checks for value, then reverts as the default fallback does.
    // Empty call data validates in a VERIFY frame, with the entry checks, the
    // shape and the delivery of the dispatcher's `validate` method, and is a plain
    // transfer anywhere else.
    fallback() payable {
        let size;
        assembly {
            size := calldatasize()
        }
        if (size != 0) {
            MethodLevelCallvalueCheck.checkCallvalue(@NonPayable);
            fallback_default_implementation();
        }
        if (inVerifyFrame()) {
            let v = enterVerify(@SelfOrSponsored);
            deliverGrant(grantAllIf(ownerSigned(v, SphincsKey(keyHash))));
        }
    }
}
