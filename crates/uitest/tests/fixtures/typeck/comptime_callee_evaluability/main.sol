pragma solcore;

// A call at a compile-time position is known when its arguments are
// and the compiler can evaluate its callee: no loop, no access to contract
// storage, only the assembly the evaluator runs, and callees that can be
// evaluated in turn (a function may call itself). Otherwise the call is a
// runtime value (SC0241, SC0240).
import * from std;
import * from std.dispatch;

function arith(x: word) returns (word) {
    return x * 2 + 1;
}
function interpreted(x: word) returns (word) {
    let r: word = 0;
    assembly {
        r := add(x, shl(1, 3))
    }
    return r;
}
function guarded(x: word) returns (word) {
    if (x > 10) {
        panic(0x01);
    }
    return x;
}
function countDown(x: word) returns (word) {
    if (x == 0) {
        return 7;
    }
    return countDown(x - 1);
}
function viaHelper(x: word) returns (word) {
    return arith(x) + interpreted(2);
}
function looping(x: word) returns (word) {
    let r: word = 0;
    while (r < x) {
        r = r + 1;
    }
    return r;
}
function viaLoop(x: word) returns (word) {
    return looping(x);
}
function environment(x: word) returns (word) {
    let r: word = 0;
    assembly {
        r := caller()
    }
    return r + x;
}
function ping(x: word) returns (word) {
    if (x == 0) {
        return 7;
    }
    return pong(x - 1);
}
function pong(x: word) returns (word) {
    if (x == 0) {
        return 7;
    }
    return ping(x - 1);
}
function takeStatic(comptime s: word) returns (word) {
    return s;
}

contract C {
    total: word;

    function reads(x: word) returns (word) {
        return total + x;
    }

    function writes(x: word) returns (word) {
        total = x;
        return x;
    }

    // Accepted: every callee can be evaluated.
    function accepted() returns (word) {
        let a: comptime<word> = arith(1);
        let b: comptime<word> = interpreted(1);
        let c: comptime<word> = guarded(1);
        let d: comptime<word> = countDown(3);
        let e: comptime<word> = viaHelper(1);
        let f: comptime<word> = Typedef.rep(uint256(4));
        return a + b + c + d + e + f + takeStatic(arith(2));
    }

    // Refused: the callee cannot be evaluated.
    function refused() returns (word) {
        let a: comptime<word> = looping(1);
        let b: comptime<word> = viaLoop(1);
        let c: comptime<word> = environment(1);
        let d: comptime<word> = ping(1);
        let e: comptime<word> = reads(1);
        let f: comptime<word> = writes(1);
        let g: comptime<word> = total;
        return a + b + c + d + e + f + g + takeStatic(looping(2));
    }
}
