pragma solcore;

import * from std;
import * from std.external;

interface IToken {
    function balanceOf(owner: address) returns (uint256);
}

// The interface's name is taken in the type namespace.
enum IToken {
    Other
}

// Only the declared functions are members of the interface.
function missing(token: IToken) returns (uint256) {
    return IToken.totalSupply(token);
}
