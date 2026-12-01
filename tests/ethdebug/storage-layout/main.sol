pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
import { uint8, uint16, uint32, uint64, uint128 } from std.unsigned;
import { int8, int16, int32, int64, int128, int256 } from std.signed;

// Where fields are stored, for the test that runs each contract and reads the
// slots that the debug information names. Every contract writes a distinctive
// value to each field it accesses.

// Types of known size in front of fields: a bool, narrow integers (with all bits
// set where the type has bits to set) and signed integers each take one whole
// slot, and everything after them is in place.
contract AfterNarrow {
    head: uint256;
    flag: bool;
    small: uint8;
    wide: uint128;
    low: int8;
    deep: int256;
    tail: uint256;
    marks: mapping(uint256 => uint256);

    function main() public returns (uint256) {
        head = uint256(2);
        flag = true;
        small = 255;
        wide = 0xffffffffffffffffffffffffffffffff;
        low = -1;
        deep = -256;
        tail = uint256(77);
        marks[uint256(5)] = uint256(55);
        return head;
    }
}

// A `()` field is no slot in std, so the field after it follows at once.
contract AfterUnit {
    v: word;
    u: ();
    w: word;
    m: mapping(word => word);

    function main() public returns (uint256) {
        v = 3;
        w = 7;
        m[9] = 99;
        return uint256(0);
    }
}

struct Pair2 {
    x: uint256;
    y: uint256;
}

// A struct and a tuple of two words take two slots each.
contract AfterCompounds {
    p: Pair2;
    after_pair: uint256;
    t: (uint256, uint256);
    after_tuple: uint256;
    m: mapping(uint256 => uint256);

    function main() public returns (uint256) {
        p = Pair2(uint256(10), uint256(11));
        after_pair = uint256(20);
        t = (uint256(50), uint256(51));
        after_tuple = uint256(60);
        m[uint256(2)] = uint256(22);
        return after_pair;
    }
}

// Fields that no code reads or writes have a slot too: `unused_pair` takes
// two, `unused_word` is one at slot 2, and `used` follows.
contract NeverAccessed {
    unused_pair: Pair2;
    unused_word: uint256;
    used: uint256;

    function main() public returns (uint256) {
        used = uint256(42);
        return used;
    }
}

// The same fields, all accessed: the slots must be the same as above.
contract Accessed {
    unused_pair: Pair2;
    unused_word: uint256;
    used: uint256;

    function main() public returns (uint256) {
        unused_pair = Pair2(uint256(1), uint256(2));
        unused_word = uint256(3);
        used = uint256(42);
        return used;
    }
}

// One field of each integer width of std, a `bool`, an `address` and a
// `bytes32`, set by a function of the contract, for the test that stores boundary
// values and reads back the bytes that each pointer names.
contract Narrow {
    u8: uint8;
    u16: uint16;
    u32: uint32;
    u64: uint64;
    u128: uint128;
    u256: uint256;
    flag: bool;
    owner: address;
    hash: bytes32;
    i8: int8;
    i16: int16;
    i32: int32;
    i64: int64;
    i128: int128;
    i256: int256;

    function setU8(v: uint8) public {
        u8 = v;
    }
    function setU16(v: uint16) public {
        u16 = v;
    }
    function setU32(v: uint32) public {
        u32 = v;
    }
    function setU64(v: uint64) public {
        u64 = v;
    }
    function setU128(v: uint128) public {
        u128 = v;
    }
    function setU256(v: uint256) public {
        u256 = v;
    }
    function setFlag(v: bool) public {
        flag = v;
    }
    function setOwner(v: address) public {
        owner = v;
    }
    function setHash(v: bytes32) public {
        hash = v;
    }
    function setI8(v: int8) public {
        i8 = v;
    }
    function setI16(v: int16) public {
        i16 = v;
    }
    function setI32(v: int32) public {
        i32 = v;
    }
    function setI64(v: int64) public {
        i64 = v;
    }
    function setI128(v: int128) public {
        i128 = v;
    }
    function setI256(v: int256) public {
        i256 = v;
    }
}

// A mapping whose value is an `address` has the entry of an address: 20 bytes at
// the low end of the slot of the entry, as for a field. `plain` has a whole slot.
contract Owners {
    head: uint256;
    owners: mapping(uint256 => address);
    plain: mapping(uint256 => uint256);

    function main() public returns (uint256) {
        head = uint256(1);
        owners[uint256(5)] = address(0x1234);
        plain[uint256(5)] = uint256(7);
        return head;
    }
}
