pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;

// A handle's ABIRepr impl lets it appear in constructors and public functions,
// and in interface functions that a contract implements.
interface IToken {
    function balanceOf(owner: address) returns (uint256);
}

interface IRegistry {
    function tokenOf(owner: address) returns (IToken);
}

contract Registry implements IRegistry {
    token: IToken;

    constructor(t: IToken) {
        token = t;
    }

    function tokenOf(owner: address) public returns (IToken) {
        return token;
    }

    function balanceThrough(t: IToken, owner: address) public returns (uint256) {
        return IToken.balanceOf(t, owner);
    }
}
