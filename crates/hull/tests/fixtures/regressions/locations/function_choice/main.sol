pragma solcore;

import * from std;
import * from std.dispatch;

function inc(v: uint256) returns (uint256) {
    return v + 1;
}

function dbl(v: uint256) returns (uint256) {
    return v * 2;
}

contract C {
    function chosen(flag: bool, x: uint256) public returns (uint256) {
        let f: function (uint256) returns (uint256) = flag ? inc : dbl;
        return f(x);
    }
}
