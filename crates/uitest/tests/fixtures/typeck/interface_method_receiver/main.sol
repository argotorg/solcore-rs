pragma solcore;

import * from std;
import * from std.external;

interface IToken {
    function transfer(to: address, amount: uint256) returns (bool);
}

interface IVault {
    function transfer(to: address, amount: uint256) returns (bool);
}

// A value that is not a handle has no interface methods.
function notAHandle(x: uint256, to: address) returns (bool) {
    return x.transfer(to, 1);
}

// Method calls on bounded type parameters are not interface method calls; the
// qualified form `IToken.transfer(h, ..)` is.
function bounded<t>(h: t, to: address) returns (bool) where t: IToken {
    return h.transfer(to, 1);
}

// The receiver's type is not known when the call is checked.
function unknown(a: address) returns (bool) {
    let send = lam (h) -> bool {
        return h.transfer(a, 1);
    };
    return send(IToken(a));
}

// A method no visible interface declares is still an undefined name.
function undeclared(h: IToken) returns (bool) {
    return h.approve(h, 1);
}
