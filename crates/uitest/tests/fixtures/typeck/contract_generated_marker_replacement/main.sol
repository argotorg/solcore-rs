pragma solcore;
import * from std;
import * from std.dispatch hiding { TupleValue };
import * from std.Generic;
import * from std.ABIGeneric;

enum TupleValue<t> {
    TupleValue(t)
}

contract Pair {
    function f(x: (uint256, uint256)) public {}
}
