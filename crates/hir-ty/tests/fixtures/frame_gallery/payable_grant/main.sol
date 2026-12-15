pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A payable method does not deliver a Grant: no entry instance applies.
contract Account {
    function approveAll(v: Verify<SelfPaid>) public payable returns (Grant) {
        return grantBoth();
    }
}
