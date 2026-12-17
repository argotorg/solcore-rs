pragma solcore;

// A function and a type alias own no names under their own, so they may be
// named like a child module the program loads.
import { f } from main.C;
import { g } from main.D;

function C() returns (word) {
    return 1;
}

type D = word;

function one() returns (D) {
    return C();
}

function two() returns (word) {
    return f();
}

function three() returns (word) {
    return g();
}
