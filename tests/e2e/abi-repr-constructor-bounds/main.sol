pragma solcore;

import * from std;
import * from std.dispatch;

// A constructor argument with an ABIRepr impl is decoded as its
// representation, with that representation's checks.
enum Level {
    Low,
    High
}

impl ABIRepr<Level, bool> {
    function toABI(x: Level) returns (bool) {
        match (x) {
            case Level.Low {
                return false;
            }
            case Level.High {
                return true;
            }
        }
    }

    function fromABI(x: bool) returns (Level) {
        if (x) {
            return Level.High;
        }
        return Level.Low;
    }
}

// #[scenario("abiReprConstructorBounds")]
// The constructor rejects a dirty bool before the Level is built.
// #[deploy(0x0000000000000000000000000000000000000000000000000000000000000002, value = 0) -> revert(0x0557dbbf)]
contract AbiReprConstructorBounds {
    high: bool;

    constructor(l: Level) {
        high = ABIRepr.toABI(l);
    }

    function high() public returns (bool) {
        return high;
    }
}
