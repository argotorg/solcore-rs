pragma solcore;

import { Binary } from lib;

// A value of a two-argument alias type called with one argument, a pair of the two argument types.
function wrongArity(g: Binary, x: word) returns (word) {
    return g((x, x));
}
