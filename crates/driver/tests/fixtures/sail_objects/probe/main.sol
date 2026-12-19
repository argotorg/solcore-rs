pragma solcore;

import * from std;
import * from std.dispatch;

// Two sites of one immutable and a library reference. The constructor's
// `setimmutable` runs before the generated copy of the runtime section, which
// overwrites it: the deployed immutable stays zero.
contract Probe {
    constructor() {
        assembly {
            setimmutable(0, "key", 42)
        }
    }

    function first() public returns (uint256) {
        let x: word;
        assembly {
            x := loadimmutable("key")
        }
        return uint256(x);
    }

    function second() public returns (uint256) {
        let x: word;
        assembly {
            x := add(loadimmutable("key"), linkersymbol("lib.sol:L"))
        }
        return uint256(x);
    }
}
