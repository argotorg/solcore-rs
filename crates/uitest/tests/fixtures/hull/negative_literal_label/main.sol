pragma solcore;

// A negative label is accepted where the negative literal expression is, with
// the same value: at `word`, at std's int8 down to -128 and at a user type.
// Out of the type's range it is rejected as the expression is.
import * from std;
import * from std.signed;
import * from std.dispatch;

enum Tenths {
    Tenths(word)
}

impl Int<Tenths> {
    function fromInteger(x: integer) returns (Tenths) {
        return Tenths(Int.fromInteger(x) * 10);
    }
}

function atWord(x: word) returns (word) {
    match (x) {
        case -1 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

function atInt8(x: int8) returns (word) {
    match (x) {
        case -1 {
            return 1;
        }
        case -0x80 {
            return 2;
        }
        case _ {
            return 0;
        }
    }
}

function atUser(x: Tenths) returns (word) {
    match (x) {
        case -1 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

function outOfRange(x: int8) returns (word) {
    match (x) {
        case -129 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

contract C {
    function run() public returns (uint256) {
        let a = atWord(1);
        let b = atInt8(int8(1));
        let c = atUser(Tenths(1));
        let d = outOfRange(int8(1));
        let e: int8 = -129;
        return 1;
    }
}
