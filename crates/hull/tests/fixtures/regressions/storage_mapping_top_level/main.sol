pragma solcore;

// A program without contracts indexes a mapping: its functions are lowered too.
//~ hull: contains "__solcore_storage_hash2"
//~ hull: contains "sload"
//~ hull: not-contains "__solcore_storage_index_slot"
//~ hull: not-contains "__solcore_storage_index_read"

import * from std;

function main() returns (uint256) {
    let entries: storage<mapping(uint256 => uint256)> = Typedef.abs(0x1234);
    entries[uint256(1)] = uint256(7);
    return entries[uint256(1)];
}
