pragma solcore;

// Integer literals at `int8`, a type with an `Int` impl: each is `int8`'s `fromInteger` on the
// literal's integer. `seven` returns one in range and `tooBig` one that `fromInteger` refuses.
// `isOne` matches against the literal `1` at `int8`, a pattern the loader leaves out.
import * from std;

function seven() returns (int8) { return 7; }

function tooBig() returns (int8) { return 200; }

function isOne(x: int8) returns (bool) {
    match (x) {
        case 1 { return true; }
        default { return false; }
    }
}
