pragma solcore;

// A numeric pattern whose type is, or mentions, a type parameter is rejected
// at the definition (SC0260): its value would depend on the type argument.
// A numeric pattern at a concrete type inside a generic function is accepted.
import * from std;
import * from std.signed;

function isZero<t>(a: t) returns (bool) where t: Int {
    match (a) {
        case 0 {
            return true;
        }
        case _ {
            return false;
        }
    }
}

function isMinusOne<t>(a: t) returns (bool) where t: Int {
    match (a) {
        case -1 {
            return true;
        }
        case _ {
            return false;
        }
    }
}

enum Boxed<t> {
    Boxed(t)
}

impl<t> Int<Boxed<t>> where t: Int {
    function fromInteger(x: integer) returns (Boxed<t>) {
        return Boxed(Int.fromInteger(x));
    }
}

function boxedOne<t>(a: Boxed<t>) returns (bool) where t: Int {
    match (a) {
        case 1 {
            return true;
        }
        case _ {
            return false;
        }
    }
}

// Accepted: the pattern's type is int8 whatever `t` is.
function concrete<t>(tag: t, x: int8) returns (bool) {
    match (x) {
        case -1 {
            return true;
        }
        case _ {
            return false;
        }
    }
}

// Accepted: the comparison the message suggests.
function viaEq<t>(a: t) returns (bool) where t: Int, t: Eq {
    return a == 0;
}
