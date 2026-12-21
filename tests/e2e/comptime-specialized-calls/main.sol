pragma solcore;

// A call of a function with `comptime` parameters whose other arguments are
// runtime values calls a clone of the function specialized for the values of
// its `comptime` arguments (equal values share one clone).
import * from std;
import * from std.dispatch;

struct SP {
    x: word;
    y: word;
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}
function addN(comptime n: word, v: word) returns (word) {
    return n + v;
}
function twoStatic(comptime a: word, comptime b: word, v: word) returns (word) {
    return a * b + v;
}
function structParam(comptime p: SP, v: word) returns (word) {
    return p.x + p.y + v;
}
function branch(comptime n: word, v: word) returns (word) {
    if (v > n) {
        return v;
    }
    return n;
}
function loop(comptime n: word, v: word) returns (word) {
    let r: word = 0;
    let i: word = 0;
    while (i < v) {
        r = r + n;
        i = i + 1;
    }
    return r;
}
function staticUse(comptime n: word, v: word) returns (word) {
    return takeStatic(n) + v;
}
function pow(comptime n: word, v: word) returns (word) {
    if (n == 0) {
        return 1;
    }
    return v * pow(n - 1, v);
}
function countDown(comptime n: word, v: word) returns (word) {
    if (v == 0) {
        return n;
    }
    return countDown(n, v - 1);
}
trait Adder<t> {
    function addTo(comptime n: word, v: t) returns (word);
}
impl Adder<word> {
    function addTo(comptime n: word, v: word) returns (word) {
        return n + v;
    }
}
function plusInteger(n: integer, v: word) returns (word) {
    return wordFromInteger(n) + v;
}
function genericStatic<t>(comptime n: t, v: word) returns (word) where t: Typedef<word> {
    return Typedef.rep(n) + v;
}
function nested(comptime n: word, v: word) returns (word) {
    return addN(n + 1, v);
}
function assignFromStatic(comptime n: word, v: word) returns (word) {
    let r: word = n;
    r = r + v;
    return r;
}
function atLeastTen(comptime n: integer, v: word) returns (word) {
    if (integerLt(n, 10)) {
        panic(0x01);
    }
    return wordFromInteger(n) + v;
}

contract ComptimeSpecializedCalls {
    function addInContract(comptime n: word, v: word) returns (word) {
        return n + v;
    }

    // #[(5) -> 7]
    function one(input: uint256) public returns (uint256) {
        return uint256(addN(2, Typedef.rep(input)));
    }

    // #[(5) -> 11]
    function two(input: uint256) public returns (uint256) {
        return uint256(twoStatic(2, 3, Typedef.rep(input)));
    }

    // One clone for two calls with the same value, two for two values.
    // #[(5) -> 22]
    function values(input: uint256) public returns (uint256) {
        let x: word = Typedef.rep(input);
        return uint256(addN(2, x) + addN(2, x) + addN(3, x));
    }

    // #[(5) -> 8]
    function structValue(input: uint256) public returns (uint256) {
        return uint256(structParam(SP(1, 2), Typedef.rep(input)));
    }

    // #[(5) -> 5]
    function runtimeBranch(input: uint256) public returns (uint256) {
        return uint256(branch(3, Typedef.rep(input)));
    }

    // #[(5) -> 10]
    function runtimeLoop(input: uint256) public returns (uint256) {
        return uint256(loop(2, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function staticInBody(input: uint256) public returns (uint256) {
        return uint256(staticUse(2, Typedef.rep(input)));
    }

    // Recursion on a decreasing `comptime` argument: one clone per value.
    // #[(5) -> 125]
    function recursionDecreasing(input: uint256) public returns (uint256) {
        return uint256(pow(3, Typedef.rep(input)));
    }

    // Recursion with the same `comptime` argument: one recursive clone.
    // #[(5) -> 2]
    function recursionSame(input: uint256) public returns (uint256) {
        return uint256(countDown(2, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function traitMethod(input: uint256) public returns (uint256) {
        return uint256(Adder.addTo(2, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function contractFunction(input: uint256) public returns (uint256) {
        return uint256(addInContract(2, Typedef.rep(input)));
    }

    // #[(5) -> 8]
    function integerParam(input: uint256) public returns (uint256) {
        return uint256(plusInteger(3, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function genericParam(input: uint256) public returns (uint256) {
        return uint256(genericStatic(uint256(2), Typedef.rep(input)));
    }

    // #[(5) -> 8]
    function nestedCall(input: uint256) public returns (uint256) {
        return uint256(nested(2, Typedef.rep(input)));
    }

    // #[(5) -> 9]
    function staticLetArgument(input: uint256) public returns (uint256) {
        let k: comptime<word> = 4;
        return uint256(addN(k, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function runtimeAssignment(input: uint256) public returns (uint256) {
        return uint256(assignFromStatic(2, Typedef.rep(input)));
    }

    // Every argument known: the call reduces as before.
    // #[(5) -> 10]
    function allKnown(input: uint256) public returns (uint256) {
        return uint256(addN(2, 3) + Typedef.rep(input));
    }

    // A panic known while compiling inside a specialized body is a runtime
    // revert of the specialized function.
    // #[(5) -> revert(0x4e487b710000000000000000000000000000000000000000000000000000000000000001)]
    function knownPanic(input: uint256) public returns (uint256) {
        return uint256(atLeastTen(3, Typedef.rep(input)));
    }
}
