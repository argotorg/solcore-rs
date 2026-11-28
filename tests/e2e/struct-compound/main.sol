pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

struct Point {
    x: uint256;
    y: uint256;
}

contract StructCompound {
    p: Point;

    function mutate() returns (uint256) {
        p = Point(100, 200);
        return 5;
    }

    // The field is read before evaluating the right-hand side, and only the
    // field is written back, so the `y` that `mutate` stores is kept.
    // #[() -> 1700]
    function compound() public returns (uint256) {
        p = Point(10, 20);
        p.x += mutate();
        return p.x * 100 + p.y;
    }

    // As in Solidity, only the field is written.
    // #[() -> 700]
    function plain() public returns (uint256) {
        p = Point(10, 20);
        p.x = mutate();
        return p.x * 100 + p.y;
    }
}
