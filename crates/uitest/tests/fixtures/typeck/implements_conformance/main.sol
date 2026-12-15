pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;

interface IToken {
    function transfer(to: address, amount: uint256) returns (bool);
    function balanceOf(owner: address) returns (uint256);
    function owner() returns (IToken);
}

trait Named<t> {
    function name(x: t) returns (word);
}

// `balanceOf` is missing.
contract Missing implements IToken {
    function transfer(to: address, amount: uint256) public returns (bool) {
        return true;
    }

    function owner() public returns (address) {
        return address(0);
    }
}

// `balanceOf` exists but cannot be called from other contracts.
contract NotPublic implements IToken {
    function transfer(to: address, amount: uint256) public returns (bool) {
        return true;
    }

    function balanceOf(owner: address) returns (uint256) {
        return 0;
    }

    function owner() public returns (address) {
        return address(0);
    }
}

// A parameter and a result have different ABI types.
contract Mismatched implements IToken {
    function transfer(to: address, amount: bool) public returns (bool) {
        return amount;
    }

    function balanceOf(owner: address) public returns (bool) {
        return true;
    }

    function owner() public returns (address) {
        return address(0);
    }
}

// Only an interface can be implemented.
contract NotAnInterface implements Named {
    function name() public returns (uint256) {
        return 0;
    }
}

contract Unknown implements IMissing {
    function f() public returns (uint256) {
        return 0;
    }
}

enum Color {
    Red,
    Blue
}

interface IPainter {
    function paint(color: Color) returns (bool);
}

// The interface itself has a function without an ABI spelling.
contract Painter implements IPainter {
    function paint(color: uint256) public returns (bool) {
        return true;
    }
}

// Parameter names do not matter, extra functions are allowed, and a handle
// is the ABI type `address`.
contract Conforming implements IToken {
    function transfer(recipient: address, value: uint256) public returns (bool) {
        return true;
    }

    function balanceOf(who: address) public returns (uint256) {
        return 0;
    }

    function owner() public returns (address) {
        return address(0);
    }

    function extra() public returns (uint256) {
        return 1;
    }
}
