pragma solcore;

import * from std;
import * from std.dispatch;

function label(g: function (word) returns (word)) returns (comptime<word>) {
    return 5;
}

contract MatchArmWrites {
    // #[(0) -> 1]
    // #[(5) -> 2]
    // #[(6) -> 1]
    function f(a: uint256) public returns (uint256) {
        let x: word = Typedef.rep(a);
        let n: word = 1;
        if (x > 0) {
            match (x) {
                case comptime label(lam (q: word) -> word {
                        match (q) {
                            case n {
                                return n;
                            }
                        }
                    }) {
                    n = 2;
                }
                default {}
            }
        }
        return uint256(n);
    }

    // #[(0) -> 1]
    // #[(5) -> 2]
    // #[(6) -> 1]
    function writeInAssembly(a: uint256) public returns (uint256) {
        let x: word = Typedef.rep(a);
        let n: word = 1;
        if (x > 0) {
            match (x) {
                case comptime label(lam (q: word) -> word {
                        match (q) {
                            case n {
                                return n;
                            }
                        }
                    }) {
                    assembly {
                        n := 2
                    }
                }
                default {}
            }
        }
        return uint256(n);
    }

    // #[(0) -> 1]
    // #[(5) -> 2]
    // #[(6) -> 1]
    function writeInLoop(a: uint256) public returns (uint256) {
        let x: word = Typedef.rep(a);
        let n: word = 1;
        for (let i: word = 0; i < x; i = primAddWord(i, 1)) {
            match (x) {
                case comptime label(lam (q: word) -> word {
                        match (q) {
                            case n {
                                return n;
                            }
                        }
                    }) {
                    n = 2;
                }
                default {}
            }
        }
        return uint256(n);
    }
}
