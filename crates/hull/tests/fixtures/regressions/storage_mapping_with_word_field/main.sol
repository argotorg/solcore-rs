pragma solcore;

// The hash helper is defined because a mapping index calls it, although the contract's only
// field is a word.
//~ hull: contains "__solcore_storage_hash2"
//~ hull: not-contains "__solcore_storage_index_slot"
//~ hull: not-contains "__solcore_storage_index_read"

import * from std;
import * from std.dispatch;

function balances() returns (storage<mapping(address => uint256)>) {
    return Typedef.abs(0x1234);
}

contract C {
    unused: uint256;

    function read(who: address) public returns (uint256) {
        let entries = balances();
        return entries[who];
    }
}
