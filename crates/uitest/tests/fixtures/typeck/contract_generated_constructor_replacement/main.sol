pragma solcore;
import * from std hiding { ABITuple };
import * from std.dispatch;

enum ABITuple<t> {
    ABITuple(t)
}

contract C {
    constructor(x: (uint256, bool)) {}
    function main() {}
}
