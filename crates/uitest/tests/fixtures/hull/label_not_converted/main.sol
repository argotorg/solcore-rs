pragma solcore;

// A label that the `Int` impl of the scrutinee's type does not convert is
// rejected with the words of the literal expression: the literal and the type.
import * from std;
import * from std.signed;
import * from std.unsigned;
import * from std.dispatch;

// A user type whose `Int` impl rejects odd integers.
enum Even {
    Even(uint256)
}

impl Int<Even> {
    function fromInteger(comptime x: integer) returns (Even) {
        let value: comptime<uint256> = Int.fromInteger(x);
        if (value % 2 == 1) {
            panic(0x01);
        }
        return Even(value);
    }
}

function signed(x: int8) returns (word) {
    match (x) {
        case 200 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

function unsigned(x: uint8) returns (word) {
    match (x) {
        case 0x100 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

function user(x: Even) returns (word) {
    match (x) {
        case 7 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

contract C {
    function run() public returns (uint256) {
        let a = signed(int8(1));
        let b = unsigned(uint8(1));
        let c = user(Even(2));
        return 1;
    }
}
