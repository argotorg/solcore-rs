pragma solcore;

// Integer literals at `int8`, a type with an `Int` impl: each is `int8`'s `fromInteger` on the
// literal's integer. `seven` returns one in range and `tooBig` one that `fromInteger` refuses.
// `isOne` matches against the literal `1` at `int8`, a pattern the loader leaves out.
// The rest are literals of 3, 5, 10, 64 hexadecimal and 78 decimal digits at the builtin types
// `word` and `integer` and at `int8`, and negative ones at `integer` and at `int8`, in range and
// out of range.
import * from std;

function seven() returns (int8) { return 7; }

function tooBig() returns (int8) { return 200; }

function isOne(x: int8) returns (bool) {
    match (x) {
        case 1 { return true; }
        default { return false; }
    }
}

function threeDigits(x: word) returns (word) { return 255; }

function fiveDigits(x: word) returns (word) { return 65535; }

function tenDigits(x: word) returns (word) { return 4294967295; }

function hexDigits(x: word) returns (word) {
    return 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
}

function longInteger(x: word) returns (integer) {
    return 57896044618658097711785492504343953926634992332820282019728792003956564819968;
}

function tenTooBig() returns (int8) { return 4294967295; }

function hexTooBig() returns (int8) {
    return 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
}

function negativeInteger(x: word) returns (integer) { return -32768; }

function negativeSmall() returns (int8) { return -100; }

function negativeTooBig() returns (int8) { return -200; }

function constantWord() returns (word) { return 255; }

function isOneWord(x: word) returns (word) {
    match (x) {
        case 1 { return 7; }
        default { return 8; }
    }
}
