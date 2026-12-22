pragma solcore;

import * from std;

// The handle type and the calls of an interface come from std.external.
interface IToken {
    function balanceOf(owner: address) returns (uint256);
}
