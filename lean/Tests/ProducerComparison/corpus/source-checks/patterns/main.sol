pragma solcore;

import * from std;
import * from std.dispatch;

enum Box<a> {
    Box(a)
}

contract RepeatedPatternBindings {
    function staticColumns(flag: bool) public returns (bool) {
        let known: word = 3;
        match (known, true) {
            case (value, value) {
                value = flag;
                return value;
            }
        }
    }

    function nestedStaticPattern(flag: bool) public returns (bool) {
        let known: word = 3;
        match (Box((known, true))) {
            case (Box((value, value))) {
                value = flag;
                return value;
            }
        }
    }

    function partialColumns(flag: bool) public returns (bool) {
        let known: word = 3;
        match (known, flag) {
            case (value, value) {
                value = flag;
                return value;
            }
        }
    }

    function runtimeColumns(flag: bool, input: uint256) public returns (bool) {
        match (Typedef.rep(input), flag) {
            case (value, value) {
                value = flag;
                return value;
            }
        }
    }

    function restoreOuter(flag: bool) public returns (uint256) {
        let value: word = 7;
        let known: word = 3;
        match (known, true) {
            case (value, value) {
                value = flag;
            }
        }
        return uint256(value);
    }

    function repeatedRuntimeBinder(input: uint256) public returns (uint256) {
        let known: word = 3;
        match (known, Typedef.rep(input)) {
            case (value, value) {
                return uint256(value);
            }
        }
    }

    function repeatedStaticBinder(input: uint256) public returns (uint256) {
        let known: word = 3;
        match (Typedef.rep(input), known) {
            case (value, value) {
                return uint256(value);
            }
        }
    }
}
