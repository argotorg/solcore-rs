pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

// A mapping in storage loads as a handle. Wrapper needs a mapping value,
// so it gets neither a derived reader nor a derived writer. The contract
// field needs the reader even when nothing reads it.

enum Wrapper {
    Wrapper(mapping(uint256 => uint256))
}

contract C {
    w: Wrapper;

    constructor() {}
}
