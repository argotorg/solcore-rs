pragma solcore;
import * from std;
import * from std.dispatch hiding { TupleValue };
import * from std.Generic;
import * from std.ABIGeneric;

enum TupleValue<t> {
    TupleValue(t)
}

contract Scalar {
    function f(x: uint256) public {}
}

contract ContractLocal {
    enum TupleValue<t> {
        TupleValue(t)
    }
    function f(x: uint256) public {}
}
