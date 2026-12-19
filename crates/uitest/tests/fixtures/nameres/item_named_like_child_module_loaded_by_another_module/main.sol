pragma solcore;

// The program loads the module `main.C` through the module `other`.
import other;

contract C {
    function f() returns (word) {
        return 2;
    }

    function main() {
        let x = f();
        assembly {
            sstore(0, x)
        }
    }
}
