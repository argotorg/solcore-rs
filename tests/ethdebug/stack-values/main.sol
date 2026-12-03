pragma solcore;
import * from std;
import * from std.dispatch;
import { uint8, uint128 } from std.unsigned;
import { int8, int256 } from std.signed;

// Parameters, a loop that updates an accumulator, and a variable whose old
// value stays on the stack after a reassignment, for the tests that run the
// compiled code and read the stack locations of its variables.
contract StackValues {
    result: uint256;

    function main() public returns (uint256) {
        // These helpers read their arguments from storage, which is 0 here, so
        // that the compiler cannot fold the calls into constants.
        let start: uint256 = result + uint256(5);
        result = mix(uint256(3), uint256(4))
            + keep(start)
            + dup_copies(start, start + uint256(2))
            + dead_tail(start)
            + branch_heads(start, start + uint256(3))
            + const_locals(start)
            + narrow_and_signed(start)
            + uninit_branch(start)
            + yul_shadow(start)
            + lambda_scope(start)
            + inline_boundary(start)
            + zero_inst_reassign(start)
            + asm_uninit(start)
            + for_shadow(start);
        return result;
    }
}

function mix(a: uint256, b: uint256) returns (uint256) {
    let acc: uint256 = uint256(0);
    for (let i: uint256 = uint256(0); i < b; i = i + uint256(1)) {
        acc = acc + a;
    }
    return acc;
}

function keep(p: uint256) returns (uint256) {
    let x: uint256 = p;
    let y: uint256 = x;
    x = x + uint256(100);
    return x * uint256(1000) + y;
}

function dup_copies(u: uint256, v: uint256) returns (uint256) {
    let first: uint256 = u + u;
    let second: uint256 = first + v + u;
    first = second + first;
    return first + u + v;
}

function dead_tail(k: uint256) returns (uint256) {
    let stale: uint256 = k + uint256(7);
    let live: uint256 = stale + uint256(1);
    let extra: uint256 = live + uint256(2);
    live = extra + k;
    return live + extra;
}

function branch_heads(x: uint256, y: uint256) returns (uint256) {
    let out: uint256 = x + y;
    if (x < y) {
        let diff: uint256 = y - x;
        out = out + diff;
    } else {
        out = out + x;
    }
    if (y < x) {
        out = out + y;
    } else {
        let bump: uint256 = x + uint256(1);
        out = out + bump;
    }
    return out + x + y;
}

function const_locals(k: uint256) returns (uint256) {
    let fixed: uint256 = uint256(42);
    let flag: bool = true;
    let uninit: uint256;
    let mid: uint256 = k + fixed;
    uninit = mid + uint256(3);
    let kw: word = toWord(k);
    let asm_var: word = 7;
    let before_asm: uint256 = mid + uint256(asm_var);
    assembly {
        asm_var := add(kw, 20)
    }
    let cond_var: word = 9;
    let before_cond: uint256 = before_asm + uint256(cond_var);
    assembly {
        if kw {
            cond_var := add(kw, 30)
        }
    }
    if (flag) {
        return uninit + before_cond + uint256(asm_var) + uint256(cond_var);
    }
    return uint256(0);
}

function narrow_and_signed(k: uint256) returns (uint256) {
    let kw: word = toWord(k);
    let c_u8: uint8 = 7;
    let r_u8: uint8 = c_u8 + Typedef.abs(kw);
    let c_u128: uint128 = 0x1234;
    let r_u128: uint128 = c_u128 + Typedef.abs(kw);
    let c_addr: address = address(0x1234);
    let r_addr: address = address(kw + 0x1000);
    let c_bool: bool = true;
    let r_bool: bool = k > uint256(0);
    let c_i8: int8 = -5;
    let r_i8: int8 = c_i8 - Typedef.abs(kw);
    let c_i256: int256 = -256;
    let r_i256: int256 = c_i256 - Typedef.abs(kw);
    let sum: uint256 = uint256(Typedef.rep(r_u8))
        + uint256(Typedef.rep(r_u128))
        + uint256(Typedef.rep(c_addr))
        + uint256(Typedef.rep(r_addr));
    let ssum: int256 = Typedef.abs(Typedef.rep(r_i8)) + r_i256;
    let zero_i256: int256 = 0;
    if (c_bool && r_bool && ssum < zero_i256) {
        return sum + uint256(1);
    }
    return uint256(0);
}

function uninit_branch(k: uint256) returns (uint256) {
    let x: word;
    let out: uint256 = uint256(0);
    if (k == uint256(1)) {
        x = 5;
        out = uint256(x);
    } else {
        let copy: word = x;
        out = k + uint256(copy) + uint256(1);
    }
    let after_copy: word = x;
    return out + uint256(after_copy);
}

function yul_shadow(k: uint256) returns (uint256) {
    let x: word = 7;
    let kw: word = toWord(k);
    let out: word = 0;
    assembly {
        let x := add(kw, 99)
        out := add(x, 1)
    }
    return uint256(out) + uint256(x);
}

function pure_rec(n: word) returns (word) {
    if (n == 0) {
        return 0;
    }
    return pure_rec(n - 1) + 1;
}

enum Carry<f, v> {
    Carry(f, v)
}

function lambda_scope(k: uint256) returns (uint256) {
    let kw: word = toWord(k);
    let f = lam (v: word) -> Carry<function(word) returns (word), word> {
        return Carry(lam (z: word) -> word { return z; }, pure_rec(v + kw));
    };
    let after_lam: uint256 = uint256(99);
    match (f(2)) {
        case Carry(_, r) {
            return uint256(r) + after_lam;
        }
    }
}

function inlined_helper(a: word) returns (Carry<function(word) returns (word), word>) {
    return Carry(lam (z: word) -> word { return z; }, pure_rec(a + 1));
}

function inline_boundary(k: uint256) returns (uint256) {
    let c: uint256 = uint256(42);
    let x: word = toWord(k) + 1;
    match (inlined_helper(x)) {
        case Carry(_, r) {
            return uint256(r) + c;
        }
    }
}

function zero_inst_reassign(k: uint256) returns (uint256) {
    let x: uint256 = k + uint256(1);
    let y: uint256 = k + uint256(2);
    let a: uint256 = x + y;
    x = uint256(99);
    let b: uint256 = a + x;
    x = y;
    let c: uint256 = b + x;
    let w: word = 7;
    let d: uint256 = c + uint256(w);
    assembly {
        w := 25
    }
    return d + uint256(w);
}

function asm_uninit(k: uint256) returns (uint256) {
    let x: word;
    let y: word;
    assembly {
        y := x
    }
    if (k == uint256(1)) {
        x = 5;
    } else {
        assembly {
            x := x
        }
    }
    return k + uint256(y) + uint256(x);
}

function for_shadow(k: uint256) returns (uint256) {
    let kw: word = toWord(k);
    let i: word = kw + 94;
    let ssum: word = 0;
    for (let i: word = 0; i < kw; i = i + 1) {
        ssum = ssum + i;
    }
    let x: word = kw + 2;
    let ysum: word = 0;
    assembly {
        for { let x := 0 } lt(x, kw) { x := add(x, 1) } {
            ysum := add(ysum, x)
        }
    }
    let out: word = ssum + ysum + i + x;
    let out2: word = out + 1;
    return uint256(out2);
}
