pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;
import { mload, shr } from std.opcodes;

// The translation of an interface, written by hand on top of std.external:
//
//     interface ICounter {
//         function add(x: uint256, y: uint256) returns (uint256);
//         function fail(code: uint256) returns (uint256);
//         function touch(x: uint256);
//         function self() returns (ICounter);
//     }
//
// The contract calls itself through a handle to its own address, so one
// deployment serves as both the caller and the callee.
struct ICounterTag {}

trait ICounterIface<self> {
    function add(s: self, x: uint256, y: uint256) returns (uint256);
    function fail(s: self, code: uint256) returns (uint256);
    function touch(s: self, x: uint256) returns (());
    function self(s: self) returns (Handle<ICounterTag>);
}

impl ICounterIface<Handle<ICounterTag>> {
    function add(s: Handle<ICounterTag>, x: uint256, y: uint256) returns (uint256) {
        return externalCall(toAddress(s), "add", (x, y), @uint256);
    }

    function fail(s: Handle<ICounterTag>, code: uint256) returns (uint256) {
        return externalCall(toAddress(s), "fail", code, @uint256);
    }

    function touch(s: Handle<ICounterTag>, x: uint256) returns (()) {
        externalCallUnit(toAddress(s), "touch", x);
    }

    function self(s: Handle<ICounterTag>) returns (Handle<ICounterTag>) {
        return externalCall(toAddress(s), "self", (), @Handle<ICounterTag>);
    }
}

function me() returns (Handle<ICounterTag>) {
    return Handle(thisAddress());
}

// An address with no code.
function nowhere() returns (Handle<ICounterTag>) {
    return Handle(address(0xdead));
}

contract ExternalCalls {
    touched: uint256;
    saved: Handle<ICounterTag>;

    // --- The callee side ---

    function add(x: uint256, y: uint256) public returns (uint256) {
        return x + y;
    }

    function fail(code: uint256) public returns (uint256) {
        revertWithError(Error(0x12345678));
        return code;
    }

    function touch(x: uint256) public {
        touched = x;
    }

    function self() public returns (address) {
        return thisAddress();
    }

    function lastTouched() public returns (uint256) {
        return touched;
    }

    // --- The caller side ---

    // #[(2, 3) -> 5]
    function callAdd(x: uint256, y: uint256) public returns (uint256) {
        return ICounterIface.add(me(), x, y);
    }

    // A function that returns nothing runs for its effect.
    // #[(9) -> 9]
    function callTouch(x: uint256) public returns (uint256) {
        ICounterIface.touch(me(), x);
        return ICounterIface.add(me(), lastTouched(), 0);
    }

    // A handle comes back from a call decoded as an address.
    // #[() -> true]
    function callSelf() public returns (bool) {
        return ICounterIface.self(me()) == me();
    }

    // The callee's revert data is passed on unchanged.
    // #[() -> (false, 4, 0x12345678)]
    function failThrough() public returns (bool, uint256, uint256) {
        return probe("failInner");
    }

    // A function that returns values, called at an address without code,
    // fails to decode the empty result with ABIInputTruncated().
    // #[() -> (false, 4, 0x08638556)]
    function callNowhere() public returns (bool, uint256, uint256) {
        return probe("addNowhere");
    }

    // A function that returns nothing, called at an address without code,
    // reverts with empty data.
    // #[() -> (false, 0, 0)]
    function touchNowhere() public returns (bool, uint256, uint256) {
        return probe("touchNowhereInner");
    }

    // The probe itself sees a successful call as such.
    // #[() -> (true, 32, 0)]
    function probeSucceeds() public returns (bool, uint256, uint256) {
        return probe("addInner");
    }

    function failInner() public returns (uint256) {
        return ICounterIface.fail(me(), 7);
    }

    function addNowhere() public returns (uint256) {
        return ICounterIface.add(nowhere(), 1, 2);
    }

    function touchNowhereInner() public {
        ICounterIface.touch(nowhere(), 1);
    }

    function addInner() public returns (uint256) {
        return ICounterIface.add(me(), 0, 0);
    }

    // A handle is kept in storage as an address.
    // #[(4, 6) -> 10]
    function storedHandle(x: uint256, y: uint256) public returns (uint256) {
        saved = me();
        return ICounterIface.add(saved, x, y);
    }
}

// Calls the function `name()` of this contract and reports whether it
// succeeded, the length of its return or revert data, and the first four bytes
// of that data.
function probe(comptime name: string) returns (bool, uint256, uint256) {
    let payload = truncate(to_bytes(bytes32(selectorOf(name, @()))), 4);
    match (raw_call(thisAddress(), uint256(0), payload)) {
        case (ok, ret) {
            let len = MemorySize.len(ret);
            let head: word = 0;
            if (len != 0) {
                head = shr(224, mload(MemoryPointer.ptr(ret)));
            }
            return (ok, uint256(len), uint256(head));
        }
    }
}
