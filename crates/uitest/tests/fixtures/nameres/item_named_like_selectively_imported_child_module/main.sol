pragma solcore;

// A contract, a trait and a data type, each named like a child module of this
// module from which the program selects a name.
import { f } from main.C;
import { g } from main.T;
import { h } from main.D;

contract C {
    function main() {
        let x = f();
        let y = g();
        let z = h();
        assembly {
            sstore(0, x)
            sstore(1, y)
            sstore(2, z)
        }
    }
}

trait T<a> {
    function m(x: a) returns (word);
}

enum D {
    D(word)
}
