pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;
import { ICounter } from counter;

// An interface declares the public functions of another contract. Its name is
// the type of a handle to such a contract, the trait of those functions, and
// a function that turns an address into a handle.
//
// The contract calls itself through a handle to its own address, so one
// deployment serves as both the caller and the callee.
function me() returns (ICounter) {
    return ICounter(thisAddress());
}

// Generic code uses the interface as a bound.
function addVia<t>(h: t, x: uint256, y: uint256) returns (uint256) where t: ICounter {
    return ICounter.add(h, x, y);
}

contract Interfaces implements ICounter {
    touched: uint256;
    saved: ICounter;

    // --- The callee side ---

    function add(x: uint256, y: uint256) public returns (uint256) {
        return x + y;
    }

    function touch(x: uint256) public {
        touched = x;
    }

    function self() public returns (address) {
        return thisAddress();
    }

    // --- The caller side ---

    // #[(2, 3) -> 5]
    function callAdd(x: uint256, y: uint256) public returns (uint256) {
        return ICounter.add(me(), x, y);
    }

    // #[(9) -> 9]
    function callTouch(x: uint256) public returns (uint256) {
        ICounter.touch(me(), x);
        return touched;
    }

    // #[() -> true]
    function callSelf() public returns (bool) {
        return ICounter.self(me()) == me();
    }

    // #[(7, 8) -> 15]
    function callGeneric(x: uint256, y: uint256) public returns (uint256) {
        let h: ICounter = me();
        return addVia(h, x, y);
    }

    // #[(4, 6) -> 10]
    function storedHandle(x: uint256, y: uint256) public returns (uint256) {
        saved = me();
        return ICounter.add(saved, x, y);
    }
}
