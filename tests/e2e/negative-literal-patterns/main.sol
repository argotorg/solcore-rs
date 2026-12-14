pragma solcore;

// A negative label is the negative literal: it matches where the expression
// `-1` at the scrutinee's type gives the same value. At std's int8 the label
// stands for `Int.fromInteger(-1)`; at `word` it is the 256-bit word of -1.
import * from std;
import * from std.signed;
import * from std.dispatch;

function signedLabel(x: int8) returns (uint256) {
    match (x) {
        case -1 {
            return 1;
        }
        case -0x80 {
            return 2;
        }
        case 127 {
            return 3;
        }
        case 0 {
            return 4;
        }
        case _ {
            return 0;
        }
    }
}

function wordLabel(x: word) returns (uint256) {
    match (x) {
        case -1 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

// #[scenario("negative_literal_patterns")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0xad27faa7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, label = "label(-1) hit -1") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xad27faa7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80, label = "label(-128) hit -0x80") -> success(0x0000000000000000000000000000000000000000000000000000000000000002)]
// #[raw(0xad27faa7000000000000000000000000000000000000000000000000000000000000007f, label = "label(127) hit 127") -> success(0x0000000000000000000000000000000000000000000000000000000000000003)]
// #[raw(0xad27faa70000000000000000000000000000000000000000000000000000000000000000, label = "label(0) hit 0") -> success(0x0000000000000000000000000000000000000000000000000000000000000004)]
// #[raw(0xad27faa70000000000000000000000000000000000000000000000000000000000000001, label = "label(1) miss 1") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xad27faa7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, label = "label(-2) miss -2") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xad27faa7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81, label = "label(-127) miss -127") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xfdcaee31ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, label = "onWord(hit -1 at word)") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xfdcaee31fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe, label = "onWord(miss at word)") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xfdcaee310000000000000000000000000000000000000000000000000000000000000001, label = "onWord(miss 1 at word)") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
contract NegativeLiteralPatterns {
    function label(x: int8) public returns (uint256) {
        return signedLabel(x);
    }

    function onWord(x: uint256) public returns (uint256) {
        match (x) {
            case uint256(w) {
                return wordLabel(w);
            }
        }
    }
}
