pragma solcore;

import * from std;
import * from std.Generic;

export { X(*) };

// This module does not derive ABI codecs, so the manual encoder is the one
// that encodes an `X`, deep inside the result's representation.
enum X {
    X(uint256)
}

impl ABIEncode<X> {
    function encodeInto(value: X, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}
