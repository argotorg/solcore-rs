pragma solcore;

//~ hull: in-order "n := 2"
//~ hull: in-order "return n"

import * from std;

function label(g: function (word) returns (word)) returns (comptime<word>) {
    return 5;
}

function main() returns (word) {
    let x: word;
    assembly {
        x := calldataload(0)
    }
    let n: word = 1;
    if (x > 0) {
        match (x) {
            case comptime label(lam (q: word) -> word {
                    match (q) {
                        case n {
                            return q;
                        }
                    }
                }) {
                n = 2;
            }
            default {}
        }
    }
    return n;
}
