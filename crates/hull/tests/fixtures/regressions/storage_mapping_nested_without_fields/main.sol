pragma solcore;

// A nested mapping index hashes twice, in a contract with no fields.
//~ hull: min-count 2 "__solcore_storage_hash2("
//~ hull: not-contains "__solcore_storage_index_slot"
//~ hull: not-contains "__solcore_storage_index_read"

import * from std;
import * from std.dispatch;

function allowances() returns (storage<mapping(address => mapping(address => uint256))>) {
    return Typedef.abs(0x1234);
}

contract C {
    function read(owner: address, spender: address) public returns (uint256) {
        let entries = allowances();
        return entries[owner][spender];
    }
}
