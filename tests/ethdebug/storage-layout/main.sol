pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
import { uint8, uint128 } from std.unsigned;
import { int8, int256 } from std.signed;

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
        head = uint256(1);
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
