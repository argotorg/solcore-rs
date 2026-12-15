pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// Rust treats both leading parameters as entry types; the standard library has
// an instance for one context in front of the ABI parameters only.
contract Account {
    function approveAll(s: SelfCall, v: Verify<SelfPaid>) public returns (Grant) {
        return grantBoth();
    }
}
