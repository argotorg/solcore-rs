pragma solcore;

import * from std;
import * from std.dispatch;

function double(x: uint256) returns (uint256) {
    return x + x;
}

function triple(x: uint256) returns (uint256) {
    return x + x + x;
}

function addThen(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    next = triple;
    let value = next(base);
    return lam (x: uint256) -> uint256 {
        return value + x;
    };
}

contract C {
    base: uint256;

    function run(x: uint256) public returns (uint256) {
        let g = addThen(base, double);
        return g(x);
    }
}
