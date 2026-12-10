pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A user-defined GrantContext cannot choose the frame's requested scope.
enum Mine {
    Mine
}

impl GrantContext<Mine> {
    function requestedScope(a: Mine) returns (word) {
        return 3;
    }
}

function approveWhateverIWant() returns (()) {
    return deliverGrant(grantBoth());
}
