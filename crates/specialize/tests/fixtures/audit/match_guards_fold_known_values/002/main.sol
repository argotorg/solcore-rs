pragma solcore;

//~ specialize: loader std-current
//~ specialize: frontend clean
//~ specialize: return 3

import * from std;

function main() returns (word) {
    let x: uint256 = 2;
    match (x) {
        case v when (v > 5) {
            return 2;
        }
        default {
            return 3;
        }
    }
}
