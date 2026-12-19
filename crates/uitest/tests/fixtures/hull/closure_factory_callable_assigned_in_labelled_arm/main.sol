pragma solcore;

import * from std;
import * from std.dispatch;

function dbl(x: word) returns (word) {
    return x + x;
}

function tpl(x: word) returns (word) {
    return x + x + x;
}

function pickLabel(comptime n: word, g: function (word) returns (word)) returns (comptime<word>) {
    return n;
}

function addThen(base: word, next: function (word) returns (word)) returns (function (word) returns (word)) {
    let five: word = 5;
    match (five) {
        case comptime pickLabel(5, lam (q: word) -> word {
                match (q) {
                    case next {
                        return next;
                    }
                }
            }) {
            next = tpl;
        }
        default {
        }
    }
    return lam (x: word) -> word {
        return next(base + x);
    };
}

contract C {
    base: uint256;

    function run(x: uint256) public returns (uint256) {
        let g = addThen(Typedef.rep(base), dbl);
        return uint256(g(Typedef.rep(x)));
    }
}
