pragma solcore;

//~ specialize: loader std-current
//~ specialize: frontend clean
//~ specialize: return 1

import * from std;

function pick(comptime x: uint256) returns (word) {
    match (x) {
        case v when (v > 5) {
            return 1;
        }
        default {
            return 0;
        }
    }
}

function main() returns (word) {
    return pick(7);
}
