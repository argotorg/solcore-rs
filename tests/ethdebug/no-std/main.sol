pragma solcore;

// A module that sees none of std's field-access classes: Hull gives each field
// its declaration index as slot, so a `()` field takes a slot here.

enum Shape {
    Dot(word),
    Seg(word, word),
    Nothing
}

enum Flip {
    Left(word),
    Right
}

struct Holder {
    s: Shape;
}

contract AfterUnit {
    v: word;
    u: ();
    w: word;

    function main() returns (word) {
        v = 3;
        w = 7;
        let r: word = w;
        assembly { mstore(0, r) return(0, 32) }
        return r;
    }
}

// Types of three and two constructors, alone and held by a struct: all are
// described, and none has a pointer.
contract Tagged {
    a: word;
    s: Shape;
    h: Holder;
    f: Flip;
    w: word;

    function main() returns (word) {
        a = 5;
        w = 9;
        let r: word = w;
        assembly { mstore(0, r) return(0, 32) }
        return r;
    }
}

// Hull assigns no slot to a bool field (it cannot be accessed in a module that
// sees no std), so the field has none; the field after it is still placed by its
// declaration index.
contract WithBool {
    a: word;
    b: bool;
    c: word;

    function main() returns (word) {
        a = 1;
        c = 9;
        let r: word = c;
        assembly { mstore(0, r) return(0, 32) }
        return r;
    }
}
