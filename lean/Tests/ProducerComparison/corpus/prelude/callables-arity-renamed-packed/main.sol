pragma solcore;

import { Binary as Pair } from lib;

// A value of a two-argument alias type, imported under another name, called with one argument, a
// pair of the two argument types.
function wrongArity(g: Pair, x: word) returns (word) {
    return g((x, x));
}
