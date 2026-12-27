pragma solcore;

import * from std;
import * from std.dispatch;

// Each id has at most one owner. The owner of an unclaimed id is the zero address.
contract Registry {
    count: uint256;
    ownerOf: mapping(uint256 => address);

    // Solidity's `public` fields have getters. Solcore's are written out.
    function count() public returns (uint256) {
        return count;
    }

    function ownerOf(id: uint256) public returns (address) {
        return ownerOf[id];
    }

    // Take an id that has no owner.
    function claim(id: uint256) public {
        if (!(ownerOf[id] == address(0))) {
            revertEmpty();
        }
        ownerOf[id] = msgSender();
        count = count + 1;
    }

    // Hand an id over. Only its owner can, and not to the zero address.
    function give(id: uint256, to: address) public {
        if (!(ownerOf[id] == msgSender())) {
            revertEmpty();
        }
        if (!(to != address(0))) {
            revertEmpty();
        }
        ownerOf[id] = to;
    }
}
