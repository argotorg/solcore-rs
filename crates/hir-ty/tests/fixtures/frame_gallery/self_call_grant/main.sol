pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A call from the account itself has no requested scope, so a Grant cannot be
// delivered to it.
contract Account {
    function approveAll(s: SelfCall) public returns (Grant) {
        return grantBoth();
    }
}
