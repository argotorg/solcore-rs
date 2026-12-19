pragma solcore;

import { Binary as Pair } from lib;

// A value of a two-argument alias type, imported under another name, called with one argument.
function wrongArity(g: Pair, x: word) returns (word) {
    return g(x);
}
