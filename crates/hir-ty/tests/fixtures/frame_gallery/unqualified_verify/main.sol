pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// The same with the unqualified constructor.
function forge() returns (Verify<SelfPaid>) {
    return Verify(0, 3);
}
