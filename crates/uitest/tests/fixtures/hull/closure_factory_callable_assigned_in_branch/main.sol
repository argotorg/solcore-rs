pragma solcore;

import * from std;
import * from std.dispatch;

function double(x: uint256) returns (uint256) {
    return x + x;
}

function triple(x: uint256) returns (uint256) {
    return x + x + x;
}

function pick(base: uint256, first: function (uint256) returns (uint256), second: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    if (base > 3) {
        first = second;
    }
    let value = first(base);
    return lam (x: uint256) -> uint256 {
        return second(value + x);
    };
}

contract C {
    base: uint256;

    function run(x: uint256) public returns (uint256) {
        let g = pick(base, double, triple);
        return g(x);
    }
}
