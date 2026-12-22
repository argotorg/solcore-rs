pragma solcore;

import * from std;
import * from std.dispatch;
import { mload, mstore } from std.opcodes;

enum Wrapped {
    Wrapped(word)
}

impl ABIAttribs<Wrapped> {
    function headSize(ty: Proxy<Wrapped>) returns (word) {
        return 32;
    }
    function isStatic(ty: Proxy<Wrapped>) returns (bool) {
        return true;
    }
}

impl ABIEncode<Wrapped> {
    function encodeInto(value: Wrapped, base: word, offset: word, tail: word) returns (word) {
        match (value) {
            case Wrapped(x) {
                mstore(base + offset, x);
                // A temporary buffer must not overlap the output word.
                let tmp = allocate_memory(64);
                mstore(tmp + 32, 99);
                return tail;
            }
        }
    }
}

contract C {
    // #[() -> 213]
    function run() public returns (uint256) {
        let encoded = abi_encode(Wrapped(213));
        assert(get_free_memory() >= MemoryPointer.ptr(encoded) + 96);
        return uint256(mload(MemoryPointer.ptr(encoded)));
    }
}
