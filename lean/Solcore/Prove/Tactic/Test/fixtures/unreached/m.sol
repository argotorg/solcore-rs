pragma solcore;

// solcore-rs tests/e2e/exhaustive-label-patterns/main.sol on the tactic tests' std: a match is
// exhaustive when its arms, labels evaluated, cover the scrutinee's type. `case 0` and `case 1`
// at `Bit` give `Bit.Zero` and `Bit.One` and need no default, under a constructor and in a tuple
// as well. The contract's three functions take a word where the e2e test takes a `uint256`, and
// the contract reaches every match, so the compiler checks each.
import * from std;

enum Bit {
    Zero,
    One
}

enum Maybe {
    Nothing,
    Just(Bit)
}

impl Int<Bit> {
    function fromInteger(x: integer) returns (Bit) {
        match (x) {
            case 0 {
                return Bit.Zero;
            }
            case _ {
                return Bit.One;
            }
        }
    }
}

function subWord(x: word, y: word) returns (word) { let r: word; assembly { r := sub(x, y) } return r; }

function toBit(w: word) returns (Bit) {
    match (w) {
        case 0 {
            return Bit.Zero;
        }
        case _ {
            return Bit.One;
        }
    }
}

function bitLabel(b: Bit) returns (word) {
    match (b) {
        case 0 {
            return 10;
        }
        case 1 {
            return 11;
        }
    }
}

function maybeLabel(m: Maybe) returns (word) {
    match (m) {
        case Maybe.Nothing {
            return 0;
        }
        case Maybe.Just(0) {
            return 1;
        }
        case Maybe.Just(1) {
            return 2;
        }
    }
}

function pairLabel(b: Bit, flag: bool) returns (word) {
    match (b, flag) {
        case (0, _) {
            return 1;
        }
        case (1, true) {
            return 2;
        }
        case (1, false) {
            return 3;
        }
    }
}

function bit(w: word) returns (word) {
    return bitLabel(toBit(w));
}

function maybe(w: word) returns (word) {
    match (w) {
        case 0 {
            return maybeLabel(Maybe.Nothing);
        }
        case _ {
            return maybeLabel(Maybe.Just(toBit(subWord(w, 1))));
        }
    }
}

function pair(w: word, flag: bool) returns (word) {
    return pairLabel(toBit(w), flag);
}


function onlyZero(b: Bit) returns (word) {
    match (b) {
        case 0 {
            return 10;
        }
    }
}
contract C {
    function main() returns (word) {
        return bit(0);
    }
}
