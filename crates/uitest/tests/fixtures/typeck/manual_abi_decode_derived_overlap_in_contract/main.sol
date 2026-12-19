pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum X {
    X(uint256)
}

enum Y {
    Y(uint256)
}

impl ABIDecode<ABIDecoder<X, CalldataWordReader>, X> {
    function decode(d: ABIDecoder<X, CalldataWordReader>, offset: word) returns (X) {
        return X(uint256(42));
    }
}

impl<r> ABIDecode<ABIDecoder<Y, r>, Y> where r: WordReader {
    function decode(d: ABIDecoder<Y, r>, offset: word) returns (Y) {
        return Y(uint256(42));
    }
}

contract C {
    function inspect(value: X, other: Y) public returns (uint256) {
        return uint256(7);
    }
}
