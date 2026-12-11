pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// The standard library's own `MethodArgsSig` instances (for the contexts that
// the dispatcher supplies) are accepted, and a contract can use them.
contract Account {
    pk: bytes32;

    function validate(v: Verify<SelfOrSponsored>) public returns (Grant) {
        return grantNone();
    }

    function rotate(s: SelfCall, key: bytes32) public returns (()) {
        pk = key;
    }
}
