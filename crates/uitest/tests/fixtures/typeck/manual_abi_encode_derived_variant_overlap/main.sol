pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum Choice<a> {
    Left(a),
    Right(bool)
}

impl ABIEncode<Choice<uint256>> {
    function encodeInto(value: Choice<uint256>, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}

contract C {
    function hello() public returns (uint256) {
        return uint256(7);
    }
}
