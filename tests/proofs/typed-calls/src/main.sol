pragma solcore;

// The contract the tests load: it calls an oracle through an interface handle.

import * from std;
import * from std.dispatch;
import * from std.external;

interface IOracle {
    function price(asset: address) returns (uint256);
    function poke();
}

contract Consumer {
    oracle: address;
    last: uint256;

    function setOracle(a: address) public {
        oracle = a;
    }

    function quote(asset: address, amount: uint256) public returns (uint256) {
        return IOracle(oracle).price(asset) * amount;
    }

    function record(asset: address) public {
        last = IOracle(oracle).price(asset);
    }

    function poke() public {
        IOracle(oracle).poke();
    }
}
