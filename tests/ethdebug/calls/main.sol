pragma solcore;
import * from std;
import * from std.dispatch;

// Calls for the tests that follow the call stack of the running code: user
// functions that call each other to depth 3, a loop that calls a function, a
// library operator on runtime operands, and a recursive function. `spinning`
// starts with a loop, and `nest` is recursive and starts with a loop, so that
// a branch back inside a function is not mistaken for a call. `operator` with
// an overflowing sum and `refuse` with zero revert. The operands are read from
// storage or from the arguments of the public functions, so that the compiler
// cannot fold the calls into constants.
contract Calls {
    seed: uint256;

    function chain(n: uint256) public returns (uint256) {
        seed = outer(n);
        return seed;
    }

    function looped(n: uint256) public returns (uint256) {
        seed = repeat(n);
        return seed;
    }

    function operator(a: uint256, b: uint256) public returns (uint256) {
        seed = a + b;
        return seed;
    }

    function recurse(n: uint256) public returns (uint256) {
        seed = down(n);
        return seed;
    }

    function spin(n: uint256) public returns (uint256) {
        seed = spinning(n);
        return seed;
    }

    function nested(n: uint256) public returns (uint256) {
        seed = nest(n);
        return seed;
    }

    function refuse(n: uint256) public returns (uint256) {
        seed = guarded(n);
        return seed;
    }
}

function outer(n: uint256) returns (uint256) {
    return middle(n) + uint256(1);
}

function middle(n: uint256) returns (uint256) {
    return inner(n) + uint256(10);
}

function inner(n: uint256) returns (uint256) {
    return n * uint256(2);
}

function repeat(n: uint256) returns (uint256) {
    let acc: uint256 = uint256(0);
    for (let i: uint256 = uint256(0); i < n; i = i + uint256(1)) {
        acc = bump(acc);
    }
    return acc;
}

function bump(x: uint256) returns (uint256) {
    return x + uint256(3);
}

function down(n: uint256) returns (uint256) {
    if (n == uint256(0)) {
        return uint256(0);
    } else {
        return down(n - uint256(1)) + uint256(1);
    }
}

function spinning(n: uint256) returns (uint256) {
    for (let i: uint256 = uint256(0); i < n; i = i + uint256(1)) {
        let ignored: uint256 = bump(i);
    }
    return n;
}

function nest(n: uint256) returns (uint256) {
    for (let i: uint256 = uint256(0); i < uint256(2); i = i + uint256(1)) {
        let ignored: uint256 = bump(i);
    }
    if (n == uint256(0)) {
        return uint256(0);
    } else {
        return nest(n - uint256(1)) + uint256(1);
    }
}

function guarded(n: uint256) returns (uint256) {
    if (n == uint256(0)) {
        revertEmpty();
    }
    return n;
}
