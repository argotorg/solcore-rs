pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum Point {
    Point(uint256, uint256)
}

impl<rest> MethodArgsSig<(Point, rest)> where rest: SigString {
    function argsSig(p: Proxy<(Point, rest)>) returns (string) {
        return "address," + SigString.sigStr(@rest);
    }
}

contract C {
    function f(p: Point, x: uint256) public returns (uint256) {
        return x;
    }
}
