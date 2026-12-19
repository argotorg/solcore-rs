pragma solcore;

// Exhaustiveness counts a label by the pattern of its value. `case 0` and
// `case 1` at `Bit` evaluate to `Bit.Zero` and `Bit.One`, so the first two
// matches need no default. A match that its evaluated arms do not cover is
// rejected, its missing case named after evaluation: `case 7` is `Bit.One`.
import * from std;
import * from std.dispatch;

enum Bit {
    Zero,
    One
}

enum Maybe {
    Nothing,
    Just(Bit)
}

impl Int<Bit> {
    function fromInteger(x: integer) returns (Bit) {
        match (x) {
            case 0 {
                return Bit.Zero;
            }
            case _ {
                return Bit.One;
            }
        }
    }
}

function covered(b: Bit) returns (word) {
    match (b) {
        case 0 {
            return 10;
        }
        case 1 {
            return 11;
        }
    }
}

function coveredUnderConstructor(m: Maybe) returns (word) {
    match (m) {
        case Maybe.Nothing {
            return 0;
        }
        case Maybe.Just(0) {
            return 1;
        }
        case Maybe.Just(7) {
            return 2;
        }
    }
}

function missingOne(b: Bit) returns (word) {
    match (b) {
        case 0 {
            return 10;
        }
    }
}

function missingUnderConstructor(m: Maybe) returns (word) {
    match (m) {
        case Maybe.Nothing {
            return 0;
        }
        case Maybe.Just(1) {
            return 2;
        }
    }
}

function missingInTuple(b: Bit, flag: bool) returns (word) {
    match (b, flag) {
        case (0, _) {
            return 1;
        }
        case (1, true) {
            return 2;
        }
    }
}

// A `comptime` label follows the same rule.
function comptimeAtWord(x: word) returns (word) {
    match (x) {
        case comptime 1 {
            return 1;
        }
    }
}

contract C {
    function run() public returns (uint256) {
        let a = covered(Bit.Zero) + coveredUnderConstructor(Maybe.Nothing);
        let b = missingOne(Bit.Zero) + missingUnderConstructor(Maybe.Nothing);
        let c = missingInTuple(Bit.One, true) + comptimeAtWord(1);
        return uint256(a + b + c);
    }
}
