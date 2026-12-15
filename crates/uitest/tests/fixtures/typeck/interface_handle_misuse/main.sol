pragma solcore;

import * from std;
import * from std.external;

interface IToken {
    function balanceOf(owner: address) returns (uint256);
}

interface IOther {
    function balanceOf(owner: address) returns (uint256);
}

function balance<t>(token: t, owner: address) returns (uint256) where t: IToken {
    return IToken.balanceOf(token, owner);
}

// An address is not a handle; `IToken(a)` makes one.
function fromAddress(a: address) returns (uint256) {
    return IToken.balanceOf(a, a);
}

// Handles of different interfaces are different types.
function otherHandle(a: address) returns (IToken) {
    return IOther(a);
}

function takesToken(t: IToken) returns (address) {
    return toAddress(t);
}

// Diagnostics name a handle by its interface.
function otherArgument(a: address) returns (address) {
    return takesToken(IOther(a));
}

// The bound needs an implementation of the interface.
function notAnImplementation(a: address) returns (uint256) {
    return balance(uint256(1), a);
}

// A handle satisfies the bound of its interface.
function ok(a: address) returns (uint256) {
    return balance(IToken(a), a);
}
