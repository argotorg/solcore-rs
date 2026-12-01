pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from swapped;

export { S(*) };

// `swapped` implements `Generic` for `S` by hand, so `S` needs
// `pragma no-generic-instance-for S` although the impl is not in this module.
struct S {
    a: uint256;
    b: uint256;
}

contract C {
    function first() public returns (uint256) {
        match (Generic.from(S(1, 2))) {
            case (x, _) {
                return x;
            }
        }
    }
}
