pragma solcore;

// A contract, a trait and a data type, each named like a child module of this
// module that the program loads with all its names.
import main.C;
import main.T;
import main.D;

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

trait T<a> {
    function m(x: a) returns (word);
}

enum D {
    D(word)
}
