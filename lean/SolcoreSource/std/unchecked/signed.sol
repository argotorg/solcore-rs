pragma solcore;

// std.unchecked.signed: unchecked (wrapping) arithmetic for int8..int256.
// The compiler desugars `+ - * / %` written inside an `unchecked { ... }` block
// to the Unchecked* classes, which this module re-exports from
// std.unchecked.unsigned. Results wrap to the type's width (signextend), so
// MIN / -1 is MIN. As in Solidity, division and modulo by zero still revert
// with Panic(0x12). The narrow instances use the private constructors in std.signed.
import * from std;
import * from std.signed;
import * from std.unchecked.unsigned;
import { sdiv, smod } from std.opcodes;

export std.unchecked.unsigned.{ UncheckedAdd, UncheckedSub, UncheckedMul, UncheckedDiv, UncheckedMod };

// --- int256 ---
impl UncheckedAdd<int256> {
    function add(x: int256, y: int256) returns (int256) {
        return Typedef.abs(Add.add(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedSub<int256> {
    function sub(x: int256, y: int256) returns (int256) {
        return Typedef.abs(Sub.sub(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedMul<int256> {
    function mul(x: int256, y: int256) returns (int256) {
        return Typedef.abs(Mul.mul(Typedef.rep(x), Typedef.rep(y)));
    }
}

impl UncheckedDiv<int256> {
    function div(x: int256, y: int256) returns (int256) {
        let d: word = nonZeroDivisor(Typedef.rep(y));
        return Typedef.abs(sdiv(Typedef.rep(x), d));
    }
}

impl UncheckedMod<int256> {
    function mod(x: int256, y: int256) returns (int256) {
        let d: word = nonZeroDivisor(Typedef.rep(y));
        return Typedef.abs(smod(Typedef.rep(x), d));
    }
}
