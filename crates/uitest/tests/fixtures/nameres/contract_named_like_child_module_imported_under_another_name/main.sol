pragma solcore;

// The contract's method `f` and the function `f` of the module `main.C`, which
// the contract reads as `g`, would both be named `main.C.f`.
import { f as g } from main.C;

contract C {
    function f() returns (word) {
        return 2;
    }

    function main() {
        let x = f();
        let y = g();
        assembly {
            sstore(0, x)
            sstore(1, y)
        }
    }
}
