pragma solcore;

// std.unchecked.unsigned: unchecked (wrapping) arithmetic for word and
// uint8..uint256.
// The compiler desugars `+ - * / %` written inside an `unchecked { ... }` block
// to the UncheckedAdd/UncheckedSub/UncheckedMul/UncheckedDiv/UncheckedMod
// classes declared here, so a block using them must import this module or
// std.unchecked.signed. Results wrap modulo 2^N. As in Solidity, division and
// modulo by zero still revert with Panic(0x12). The narrow instances live in std.unsigned.
import * from std;
import * from std.unsigned;
import { iszero } from std.opcodes;

export { UncheckedAdd, UncheckedSub, UncheckedMul, UncheckedDiv, UncheckedMod, nonZeroDivisor };

trait UncheckedAdd<t> {
    function add(l: t, r: t) returns (t);
}

trait UncheckedSub<t> {
    function sub(l: t, r: t) returns (t);
}

trait UncheckedMul<t> {
    function mul(l: t, r: t) returns (t);
}

trait UncheckedDiv<t> {
    function div(l: t, r: t) returns (t);
}

trait UncheckedMod<t> {
    function mod(l: t, r: t) returns (t);
}

// Reverts with Panic(0x12) when `b` is zero; otherwise returns it.
function nonZeroDivisor(b: word) returns (word) {
    if (tobool(iszero(b))) {
        panic(0x12);
    }
    return b;
}

// --- word ---
impl UncheckedAdd<word> {
    function add(x: word, y: word) returns (word) {
        return Add.add(x, y);
    }
}

impl UncheckedSub<word> {
    function sub(x: word, y: word) returns (word) {
        return Sub.sub(x, y);
    }
}

impl UncheckedMul<word> {
    function mul(x: word, y: word) returns (word) {
        return Mul.mul(x, y);
    }
}

impl UncheckedDiv<word> {
    function div(x: word, y: word) returns (word) {
        return uDivChecked(x, y);
    }
}

impl UncheckedMod<word> {
    function mod(x: word, y: word) returns (word) {
        return uModChecked(x, y);
    }
}

// --- uint256 ---
impl UncheckedAdd<uint256> {
    function add(x: uint256, y: uint256) returns (uint256) {
        return Typedef.abs(Add.add(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedSub<uint256> {
    function sub(x: uint256, y: uint256) returns (uint256) {
        return Typedef.abs(Sub.sub(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedMul<uint256> {
    function mul(x: uint256, y: uint256) returns (uint256) {
        return Typedef.abs(Mul.mul(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedDiv<uint256> {
    function div(x: uint256, y: uint256) returns (uint256) {
        return Typedef.abs(uDivChecked(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedMod<uint256> {
    function mod(x: uint256, y: uint256) returns (uint256) {
        return Typedef.abs(uModChecked(Typedef.rep(x), Typedef.rep(y)));
    }
}
