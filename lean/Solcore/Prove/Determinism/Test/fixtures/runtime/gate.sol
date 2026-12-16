pragma solcore;

import * from std;

function selector() returns (word) {
    let s: word;
    assembly { s := shr(224, calldataload(0)) }
    return s;
}

// The contract writes its runtime entry: calldata whose selector is 0x12345678 reverts with the
// word 42, and any other calldata makes `main` return.
contract Gate {
    function main() {
        if (nonzero(eqWord(selector(), 0x12345678))) {
            fail(42);
        }
    }
}
