pragma solcore;

import * from std;
import * from std.external;

export { ICounter };

// `add` is also the method of std's `Add`, so `h.add(..)` needs the type of
// `h` to pick the interface.
interface ICounter {
    function add(x: uint256, y: uint256) returns (uint256);
}
