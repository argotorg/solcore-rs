pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

// The counterpart of storage-adt-recursive-fail.sol: skipping storage
// derivation for a type that names itself, here through `memory`, is a SKIP,
// not a hard error. The type still gets its Generic instance. This fixture uses
// only the non-recursive Point at runtime.

enum IntList {
    Nil,
    Cons(uint256, memory<IntList>)
}

function first(xs: IntList) returns (uint256) {
    match (xs) {
        case IntList.Nil {
            return uint256(0);
        }
        case IntList.Cons(x, _) {
            return x;
        }
    }
}

// A non-recursive neighbour in the same module still gets its storage
// instances, so the skip is per-type rather than per-module.
enum Point {
    Point(uint256, uint256)
}

// #[scenario("storage_adt_recursive_ok")]
// constructor() derives storage only for the non-recursive Point
// #[deploy(0x) -> success]
contract C {
    p: Point;

    constructor() {
        p = Point(uint256(1), uint256(2));
        assert(StorageSize.size(@Point) == 2);
    }
}
