pragma solcore;

import * from std;
import * from std.dispatch;

// A tuple of variables as an assignment target is a simultaneous assignment:
// every value on the right is read before any variable on the left is written.

function foldedLiterals() returns (uint256) {
    let x: uint256 = uint256(1);
    let y: uint256 = uint256(2);
    (x, y) = (uint256(7), uint256(8));
    return x * uint256(10) + y;
}

function foldedSwap() returns (uint256) {
    let x: uint256 = uint256(1);
    let y: uint256 = uint256(2);
    (x, y) = (y, x);
    return x * uint256(10) + y;
}

contract TupleAssign {
    // #[() -> 78]
    function literalsAtCompileTime() public returns (uint256) {
        return foldedLiterals();
    }

    // #[() -> 21]
    function swapAtCompileTime() public returns (uint256) {
        return foldedSwap();
    }

    // #[(3, 5) -> 53]
    // #[(0, 9) -> 90]
    function swap(a: uint256, b: uint256) public returns (uint256) {
        let x: uint256 = a;
        let y: uint256 = b;
        (x, y) = (y, x);
        return x * uint256(10) + y;
    }

    // #[(1, 2, 3) -> 231]
    function rotate(a: uint256, b: uint256, c: uint256) public returns (uint256) {
        let x: uint256 = a;
        let y: uint256 = b;
        let z: uint256 = c;
        (x, y, z) = (y, z, x);
        return x * uint256(100) + y * uint256(10) + z;
    }

    // #[(4, 6) -> 46]
    function literalsThenRead(a: uint256, b: uint256) public returns (uint256) {
        let x: uint256 = uint256(0);
        let y: uint256 = uint256(0);
        (x, y) = (a, b);
        return x * uint256(10) + y;
    }

    // #[(2, 3) -> 52]
    function overlap(a: uint256, b: uint256) public returns (uint256) {
        let x: uint256 = a;
        let y: uint256 = b;
        (x, y) = (x + y, x);
        return x * uint256(10) + y;
    }
}
