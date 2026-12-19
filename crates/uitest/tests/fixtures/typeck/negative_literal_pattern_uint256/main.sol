pragma solcore;

// A literal pattern at `uint256` outside 0 to 2^256-1 is rejected with the
// words of the literal expression.
import * from std;

function negative(x: uint256) returns (word) {
    match (x) {
        case -1 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}

function large(x: uint256) returns (word) {
    match (x) {
        case 115792089237316195423570985008687907853269984665640564039457584007913129639936 {
            return 1;
        }
        case _ {
            return 0;
        }
    }
}
