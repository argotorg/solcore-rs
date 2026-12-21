pragma solcore;

//~ hull: valid
//~ hull: not-contains "struct_get_"
//~ hull: not-contains "struct_set_"
//~ hull: not-contains "Derived_CanStore_load"
//~ hull: contains "CanStore_load_"
//~ hull: contains "CanWrite_write_"
//~ hull: contains "(0, to)"
//~ hull: contains "(2, Add_add_"

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

struct Owned {
    owner: address;
    pending: address;
    since: uint256;
}

// Field reads and writes, including a compound assignment, load and store only
// the field: no access goes through the whole struct.
contract C {
    owned: Owned;

    constructor() {
        owned = Owned(msgSender(), address(1), uint256(1));
    }

    function getOwner() public returns (address) {
        return owned.owner;
    }

    function setOwner(to: address) public {
        owned.owner = to;
    }

    function transferOwnership(to: address) public {
        require(msgSender() == owned.owner, "not the owner");
        owned.owner = to;
    }

    function bump() public returns (uint256) {
        owned.since += uint256(1);
        return owned.since;
    }
}
