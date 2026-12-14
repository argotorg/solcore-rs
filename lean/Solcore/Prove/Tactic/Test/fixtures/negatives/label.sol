pragma solcore;

// Negative labels (evidence/y14/negative_label.sol on the tests' base std): at int8 a label is
// Int.fromInteger of the literal, at word the literal's word (2^256 - 1 for -1).
import * from std;

function sign(x: int8) returns (word) {
    match (x) {
        case -1 { return 1; }
        case -128 { return 2; }
        case 0 { return 3; }
        default { return 0; }
    }
}

function allOnes(x: word) returns (word) {
    match (x) {
        case -1 { return 1; }
        default { return 0; }
    }
}
