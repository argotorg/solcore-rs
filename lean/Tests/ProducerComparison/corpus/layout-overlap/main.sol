pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum X {
    X(uint256)
}

impl ABIAttribs<X> {
    function headSize(p: Proxy<X>) returns (word) {
        return 64;
    }
    function isStatic(p: Proxy<X>) returns (bool) {
        return false;
    }
}
function entry() returns (word) { return 1; }
