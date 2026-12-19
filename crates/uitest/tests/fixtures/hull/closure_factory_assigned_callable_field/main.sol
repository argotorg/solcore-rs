pragma solcore;

import * from std;
import * from std.dispatch;

function double(x: uint256) returns (uint256) {
    return x + x;
}

struct Rec {
    invoke: function (uint256) returns (uint256);
    extra: uint256;
}

function mk(base: uint256, rec: Rec) returns (function (uint256) returns (uint256)) {
    rec.extra += 1;
    return lam (x: uint256) -> uint256 {
        let invoke = rec.invoke;
        return invoke(base + x + rec.extra);
    };
}

contract C {
    base: uint256;

    function run(x: uint256) public returns (uint256) {
        let g = mk(base, Rec(double, 1));
        return g(x);
    }
}
