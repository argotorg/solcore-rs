pragma solcore;

import * from std;
import * from std.dispatch;

// The removed pragma is ignored like any unknown pragma.
pragma entry-type NotDefinedHere;

contract C {
    function f(x: uint256) public returns (uint256) {
        return x;
    }
}
