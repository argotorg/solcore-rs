pragma solcore;

import * from std;
import * from std.dispatch;
import { Grant, grantBoth, deliverGrant } from std.delivery;
import * from std.frame;

contract VerifyDispatch {
    // #[() -> revert(0x4c826f1c)]
    function validate(v: Verify<SelfPaid>) public returns (Grant) {
        return grantBoth();
    }

    // #[() -> revert(0x4c826f1c)]
    function probe() public returns (bool) {
        let v: Verify<SelfPaid>;
        return proves(v, @LeanSphincs, SphincsKey(bytes32(7)), Msg.SigHash);
    }

    // #[() -> revert(0x4c826f1c)]
    function deliverUninitialized() public returns (()) {
        let v: Verify<SelfPaid>;
        deliverGrant(grantBoth());
    }
}
