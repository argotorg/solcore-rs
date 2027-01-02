pragma solcore;

// A mapping reached through a free function is indexed in a contract with no fields: the
// storage index intrinsics are lowered and the hash helper is defined.
//~ hull: contains "__solcore_storage_hash2"
//~ hull: contains "sload"
//~ hull: contains "sstore"
//~ hull: not-contains "__solcore_storage_index_slot"
//~ hull: not-contains "__solcore_storage_index_read"

import * from std;
import * from std.dispatch;

function balances() returns (storage<mapping(address => uint256)>) {
    return Typedef.abs(0x1234);
}

contract C {
    function read(who: address) public returns (uint256) {
        let entries = balances();
        return entries[who];
    }

    function write(who: address, amount: uint256) public {
        let entries = balances();
        entries[who] = amount;
    }
}
