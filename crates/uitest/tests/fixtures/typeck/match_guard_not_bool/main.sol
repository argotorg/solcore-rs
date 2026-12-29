pragma solcore;

import * from std;

// A guard must have type bool.
function f(x: uint256) returns (uint256) {
    match (x) {
        case y when (y) {
            return y;
        }
        default {
            return 0;
        }
    }
}
