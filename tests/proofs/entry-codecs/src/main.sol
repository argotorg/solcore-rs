pragma solcore;

// The contracts of the entry tests (proofs/EntryCodecsTest): a public method for each one-word
// type std decodes from calldata, methods that mix them, a tuple parameter, several results,
// a single tuple result, several results after a string argument, and dispatch with and without
// call value and declared fallbacks.
import * from std;
import * from std.dispatch;
import * from std.signed;
import * from std.unsigned;

contract Words {
    function flag(x: bool) public returns (bool) { return x; }
    function b4(x: bytes4) public returns (bytes4) { return x; }
    function b32(x: bytes32) public returns (bytes32) { return x; }
    function who(a: address) public returns (address) { return a; }
    function i256(x: int256) public returns (int256) { return x; }
}

contract UnsignedWidths {
    function u8(x: uint8) public returns (uint8) { return x; }
    function u16(x: uint16) public returns (uint16) { return x; }
    function u32(x: uint32) public returns (uint32) { return x; }
    function u64(x: uint64) public returns (uint64) { return x; }
    function u128(x: uint128) public returns (uint128) { return x; }
}

contract SignedWidths {
    function i8(x: int8) public returns (int8) { return x; }
    function i16(x: int16) public returns (int16) { return x; }
    function i32(x: int32) public returns (int32) { return x; }
    function i64(x: int64) public returns (int64) { return x; }
    function i128(x: int128) public returns (int128) { return x; }
}

contract Mixed {
    function mixed(a: bool, b: uint256, c: int16) public returns (uint256) { return b; }
    function six(a: bool, b: uint8, c: address, d: bytes4, e: int64, f: uint256) public returns (int64) {
        return e;
    }
    function pair(t: (bool, uint8)) public returns (uint8) {
        match (t) {
            case (a, b) {
                return b;
            }
        }
    }
}

contract Results {
    saved: uint256;

    function two(x: uint256, y: uint256) public returns (uint256, uint256) {
        return (x, y);
    }

    function triple(a: address, b: bool, c: uint8) public returns (address, bool, uint8) {
        return (a, b, c);
    }

    function exchange(x: uint256) public returns (uint256, uint256) {
        let old = saved;
        saved = x;
        return (old, saved);
    }

    function wrapped(x: uint256, y: uint256) public returns ((uint256, uint256)) {
        return (y, x);
    }
}

contract Measured {
    function measure(a: uint256, b: memory<string>) public returns (uint256, uint256) {
        return (a, uint256(strlen(b)));
    }
}

contract Payments {
    function echo(x: bool) public payable returns (bool) { return x; }
    function open() public returns (bool) { return true; }
}

contract GuardedFallback {
    function fits_() public returns (bool) { return true; }
    function fits(a: address, b: address) public returns (bool) { return a == b; }

    fallback() {}
}

contract PayableFallback {
    fallback() payable {}
}
