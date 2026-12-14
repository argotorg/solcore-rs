pragma solcore;

// A one-constructor type at a public method, written for this project: the compiler derives its
// ABIAttribs, ABIEncode and ABIDecode over ABITuple<(uint256, uint256)>, the type's fields as an ABI
// tuple (StdProofsTest/TDerived.lean).
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

export { Pt(*) };

enum Pt {
    Pt(uint256, uint256)
}

contract Derived {
    function echo(p: Pt) public returns (Pt) {
        return p;
    }
}
