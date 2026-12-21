pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import { sload, sstore } from std.opcodes;

struct Point {
    x: uint256;
    y: uint256;
}

impl StorageSize<Point> {
    function size(p: Proxy<Point>) returns (word) {
        return 1;
    }
}

impl CanStore<storage<Point>, Point> {
    function store(p: storage<Point>, value: Point) where storage<Point>: CanWrite<Point> {
        CanWrite.write(p, value);
    }
    function load(p: storage<Point>) returns (Point) {
        let n: word = sload(200);
        sstore(200, n + 1);
        return Point(uint256(n), 20);
    }
}

impl CanWrite<storage<Point>, Point> {
    function write(p: storage<Point>, value: Point) {}
}

contract StructLoadOnce {
    p: Point;

    // With hand-written storage impls a store to a field loads the struct
    // after its right-hand side is evaluated, so it keeps what the right-hand
    // side stored.
    // #[() -> 1]
    function store() public returns (uint256) {
        sstore(200, 0);
        p.x = 5;
        return uint256(sload(200));
    }

    // Each read of a field loads the struct as well.
    // #[() -> 2]
    function compound() public returns (uint256) {
        sstore(200, 0);
        p.x += 5;
        return uint256(sload(200));
    }

    // #[() -> 2]
    function unary() public returns (uint256) {
        sstore(200, 0);
        p.x ~=;
        return uint256(sload(200));
    }

    // A compound assignment loads the struct as often as the assignment it
    // stands for.
    // #[() -> 2]
    function plain() public returns (uint256) {
        sstore(200, 0);
        p.x = p.x + 5;
        return uint256(sload(200));
    }

    // #[() -> 3]
    function explicitOperand() public returns (uint256) {
        sstore(200, 0);
        p.x += p.y;
        return uint256(sload(200));
    }
}
