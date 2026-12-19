pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum X {
    X(uint256)
}

impl ABIEncode<X> {
    function encodeInto(value: X, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}
function entry() returns (word) { return 1; }
