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

// Writes storage slot 1 and returns the word 9: the frame stops with the write kept, and the
// returned word is dropped.
contract Store {
    function main() returns (word) {
        assembly { sstore(1, 7) }
        return 9;
    }
}

// Ends the frame with RETURN of the word 5.
contract Emit {
    function main() {
        assembly {
            mstore(0, 5)
            return(0, 32)
        }
    }
}

// Writes storage slot 2 and ends the frame with STOP.
contract Halt {
    function main() {
        assembly {
            sstore(2, 3)
            stop()
        }
    }
}
