pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// The frame supplies the requested scope to deliverGrant.
function approveThree() returns (()) {
    return deliverGrant(3, grantBoth());
}
