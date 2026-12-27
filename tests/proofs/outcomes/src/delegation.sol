pragma solcore;

import * from std;
import * from std.dispatch;

// A mapping from `address` to `address`: std's proofs have no mapping laws at these types.
contract Delegation {
    delegateOf: mapping(address => address);

    function delegateOf(who: address) public returns (address) {
        return delegateOf[who];
    }

    function setDelegate(to: address) public {
        delegateOf[msgSender()] = to;
    }
}
