pragma solcore;

import { Binary } from lib;

// A value of a two-argument alias type called with one argument.
function wrongArity(g: Binary, x: word) returns (word) {
    return g(x);
}
