pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

// Storage derivation skips a data type that names itself, here through
// `memory`: it derives no StorageSize and no storage(T):CanStore(T) for it.
// Using one as a contract field must therefore fail: the field's CanStore
// obligation has no instance.
//
// The failure surfaces at the use site (the field assignment), not at
// derivation time.

enum IntList {
    Nil,
    Cons(uint256, memory<IntList>)
}

contract C {
    xs: IntList;

    constructor() {
        xs = IntList.Nil;
    }
}
