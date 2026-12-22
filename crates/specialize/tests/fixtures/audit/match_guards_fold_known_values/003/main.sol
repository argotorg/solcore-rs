pragma solcore;

//~ specialize: loader std-current
//~ specialize: frontend clean
//~ specialize: return none

import * from std;

function main(limit: uint256) returns (word) {
    let x: uint256 = 7;
    match (x) {
        case v when (v > limit) {
            return 2;
        }
        default {
            return 3;
        }
    }
}
