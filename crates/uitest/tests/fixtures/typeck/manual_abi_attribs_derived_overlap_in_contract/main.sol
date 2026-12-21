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

contract C {
    function inspect(value: X) public returns (uint256) {
        return uint256(7);
    }
}
