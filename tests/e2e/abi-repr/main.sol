pragma solcore;

import * from std;
import * from std.dispatch;

// A user type with an ABIRepr impl appears in public signatures as its
// representation: its selector, decoding and encoding are those of `r`.

// A struct represented as the `uint256` it wraps.
struct Celsius {
    degrees: uint256;
}

impl ABIRepr<Celsius, uint256> {
    function toABI(x: Celsius) returns (uint256) {
        return x.degrees;
    }

    function fromABI(x: uint256) returns (Celsius) {
        return Celsius(x);
    }
}

// An enum represented as a `bool`. Decoding rejects a dirty bool before
// `fromABI` runs.
enum Level {
    Low,
    High
}

impl ABIRepr<Level, bool> {
    function toABI(x: Level) returns (bool) {
        match (x) {
            case Level.Low {
                return false;
            }
            case Level.High {
                return true;
            }
        }
    }

    function fromABI(x: bool) returns (Level) {
        if (x) {
            return Level.High;
        }
        return Level.Low;
    }
}

// #[scenario("abi_repr")]
// The constructor decodes a Celsius from an ABI uint256 (20).
// #[deploy(0x0000000000000000000000000000000000000000000000000000000000000014) -> success]
// #[raw(0x5001f3b5, label = "base() -> 20") -> success(0x0000000000000000000000000000000000000000000000000000000000000014)]
// #[raw(0x3e3d6f370000000000000000000000000000000000000000000000000000000000000005, label = "warm(uint256) decodes and encodes Celsius as uint256") -> success(0x0000000000000000000000000000000000000000000000000000000000000006)]
// #[raw(0x04821a9c00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000003, label = "flip(true, 3) -> (false, 3)") -> success(0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)]
// #[raw(0x04821a9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004, label = "flip(false, 4) -> (true, 4)") -> success(0x00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004)]
// #[raw(0x04821a9c00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004, label = "flip(2, 4) reverts with DirtyHigherBitsForBool()") -> revert(0x0557dbbf)]
contract Thermo {
    initial: uint256;

    constructor(c: Celsius) {
        initial = c.degrees;
    }

    function base() public returns (uint256) {
        return initial;
    }

    function warm(c: Celsius) public returns (Celsius) {
        return Celsius(c.degrees + 1);
    }

    function flip(l: Level, c: Celsius) public returns (Level, Celsius) {
        match (l) {
            case Level.Low {
                return (Level.High, c);
            }
            case Level.High {
                return (Level.Low, c);
            }
        }
    }
}
