pragma solcore;

import * from std;
import * from std.dispatch;

// A mapping reached through a free function, in a contract that declares no fields. The
// storage index lowering and its hash helper do not depend on the contract's fields.
function balances() returns (storage<mapping(uint256 => uint256)>) {
    return Typedef.abs(0x1234);
}

contract NoFields {
    // #[send(1, 5)]
    // #[send(2, 9)]
    function write(key: uint256, amount: uint256) public {
        let entries = balances();
        entries[key] = amount;
    }

    // #[(1) -> 5]
    // #[(2) -> 9]
    // #[(3) -> 0]
    function read(key: uint256) public returns (uint256) {
        let entries = balances();
        return entries[key];
    }

    // The slot is keccak256(base, key), the layout of a mapping field at slot `base`.
    // #[(1) -> 5]
    function raw(key: uint256) public returns (uint256) {
        let k: word = Typedef.rep(key);
        let out: word;
        assembly {
            mstore(0, 0x1234)
            mstore(32, k)
            out := sload(keccak256(0, 64))
        }
        return uint256(out);
    }
}
