pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A context value made in user code by the qualified constructor. The
// constructor of `Verify` is not exported.
function forge() returns (Verify<SelfPaid>) {
    return Verify.Verify(0, 3);
}
