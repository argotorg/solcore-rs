pragma solcore;

import * from std;
import * from std.dispatch;

function five(comptime n: word) returns (comptime<word>) {
    return n;
}

function mk() returns (function (word) returns (word)) {
    return lam (x: word) -> word {
        match (x) {
            case comptime five(5) {
                return 1;
            }
            default {
                return 2;
            }
        }
    };
}

function classify(v: word) returns (word) {
    let h = lam (x: word) -> word {
        match (x) {
            case comptime five(5) {
                return 1;
            }
            default {
                return 2;
            }
        }
    };
    return h(v);
}

contract LambdaMatchLabels {
    // #[(5) -> 1]
    // #[(6) -> 2]
    function f(v: uint256) public returns (uint256) {
        let g = mk();
        return uint256(g(Typedef.rep(v)));
    }

    // #[(5) -> 1]
    // #[(6) -> 2]
    function local(v: uint256) public returns (uint256) {
        return uint256(classify(Typedef.rep(v)));
    }
}
