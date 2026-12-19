pragma solcore;

import * from std;
import * from std.dispatch;

function double(x: uint256) returns (uint256) {
    return x + x;
}

function addThen(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    match (Typedef.rep(base)) {
        case next {
            assembly {
                next := add(next, 1)
            }
            base = uint256(next);
        }
    }
    return lam (x: uint256) -> uint256 {
        return next(base + x);
    };
}

contract C {
    base: uint256;

    function run(x: uint256) public returns (uint256) {
        let g = addThen(base, double);
        return g(x);
    }
}
