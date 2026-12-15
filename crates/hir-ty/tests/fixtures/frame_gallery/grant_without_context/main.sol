pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// a grant without a VERIFY context. Nothing says which scope the
// frame requested, so no entry instance applies.
contract Account {
    function approveAll() public returns (Grant) {
        return grantBoth();
    }
}
