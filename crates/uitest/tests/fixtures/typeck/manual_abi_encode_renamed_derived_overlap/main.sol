pragma solcore;

import { ABIAttribs, ABIDecode, WordReader, ABIDecoder, ABIEncode as Enc, uint256 } from std;
import * from std.Generic;
import * from std.ABIGeneric;

// `Enc` is std's `ABIEncode`, so this impl overlaps the encoder derived for `X`.
enum X {
    X(uint256)
}

impl Enc<X> {
    function encodeInto(value: X, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}
