pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

// With std.ABIGeneric in scope, `Celsius` also derives a Generic ABI layout,
// which would compete with its ABIRepr codec.
struct Celsius {
    degrees: uint256;
}

impl ABIRepr<Celsius, uint256> {
    function toABI(x: Celsius) returns (uint256) {
        return x.degrees;
    }

    function fromABI(x: uint256) returns (Celsius) {
        return Celsius(x);
    }
}

// Excluded from the derivation, `Kelvin` is spelled as its representation.
pragma no-generic-instance-for Kelvin;

struct Kelvin {
    degrees: uint256;
}

impl ABIRepr<Kelvin, uint256> {
    function toABI(x: Kelvin) returns (uint256) {
        return x.degrees;
    }

    function fromABI(x: uint256) returns (Kelvin) {
        return Kelvin(x);
    }
}

// A word typedef gets a single-word ABI layout from std's fallback, which
// would also compete with its ABIRepr codec.
pragma no-generic-instance-for Wei;

struct Wei {
    amount: uint256;
}

impl Typedef<Wei, word> {
    function abs(w: word) returns (Wei) {
        return Wei(uint256(w));
    }

    function rep(x: Wei) returns (word) {
        return Typedef.rep(x.amount);
    }
}

impl ABIRepr<Wei, uint256> {
    function toABI(x: Wei) returns (uint256) {
        return x.amount;
    }

    function fromABI(x: uint256) returns (Wei) {
        return Wei(x);
    }
}

contract Thermo {
    function warm(c: Celsius) public returns (uint256) {
        return c.degrees;
    }

    function cool(k: Kelvin) public returns (Kelvin) {
        return k;
    }

    function double(w: Wei) public returns (uint256) {
        return w.amount + w.amount;
    }
}
