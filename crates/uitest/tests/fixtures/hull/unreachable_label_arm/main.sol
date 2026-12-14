pragma solcore;

// A label is evaluated at compile time and matched as the pattern of its
// value. An arm whose label evaluates to a pattern of an earlier arm is never
// selected: SC0418 warns of it once per arm, whatever the instances.
import * from std;
import * from std.signed;
import * from std.dispatch;

// `fromInteger` divides by ten: `10` and `15` are both `Coarse(1)`.
enum Coarse {
    Coarse(word)
}

impl Int<Coarse> {
    function fromInteger(x: integer) returns (Coarse) {
        return Coarse(Int.fromInteger(x) / 10);
    }
}

function coarse(x: Coarse) returns (word) {
    match (x) {
        case 10 {
            return 1;
        }
        case 15 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

// Two spellings of one value of int8.
function spellings(x: int8) returns (word) {
    match (x) {
        case -1 {
            return 1;
        }
        case -0x1 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

// The same spelling twice is the type checker's SC0303: SC0418 does not repeat it.
function repeated(x: int8) returns (word) {
    match (x) {
        case 1 {
            return 1;
        }
        case 1 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

// Two instances of a generic function, one warning: the label's type is
// concrete (a numeric pattern at `t` itself is SC0260).
function generic<t>(tag: t, x: int8) returns (word) {
    match (x) {
        case 0 {
            return 1;
        }
        case 0x0 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

// Distinct values: no warning.
function distinct(x: Coarse) returns (word) {
    match (x) {
        case 10 {
            return 1;
        }
        case 20 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

contract C {
    function run() public returns (uint256) {
        let a = coarse(Coarse(1));
        let b = spellings(int8(1));
        let c = repeated(int8(1));
        let d = generic(int8(1), int8(1));
        let e = generic(int16(1), int8(1));
        let f = distinct(Coarse(2));
        return 1;
    }
}
