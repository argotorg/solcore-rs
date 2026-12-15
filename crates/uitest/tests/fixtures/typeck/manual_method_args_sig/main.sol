pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum Point {
    Point(uint256, uint256)
}

impl MethodArgsSig<Point> {
    function argsSig(p: Proxy<Point>) returns (string) {
        return "address";
    }
}

contract C {
    function f(p: Point) public returns (uint256) {
        return 1;
    }
}
