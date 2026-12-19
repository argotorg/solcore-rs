pragma solcore;

//~ specialize: loader fixture
//~ specialize: frontend clean
//~ specialize: no-closure-dispatch

import * from std;
import * from std.dispatch;

// A function that returns a closure capturing both a value and a function.
// The value argument is an effectful contract field read, so the call cannot
// be inlined and the closure must be built from the function's specialization.

function double(x: uint256) returns (uint256) {
    return x + x;
}

function triple(x: uint256) returns (uint256) {
    return x + x + x;
}

function addThen(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    return lam (x: uint256) -> uint256 {
        return next(base + x);
    };
}

// The captured function is also used before the closure is returned.
function shiftThen(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    let shifted = next(base);
    return lam (x: uint256) -> uint256 {
        return next(shifted + x);
    };
}

function adjustThen(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    let shifted = base;
    shifted = shifted + 1;
    if (base > 3) {
        shifted = shifted + 2;
    }
    return lam (x: uint256) -> uint256 {
        return next(shifted + x);
    };
}

function shiftInAssembly(base: uint256, next: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    let value: word = Typedef.rep(base);
    assembly {
        value := add(value, 4)
    }
    let shifted = uint256(value);
    return lam (x: uint256) -> uint256 {
        return next(shifted + x);
    };
}

function combine(base: uint256, first: function (uint256) returns (uint256), second: function (uint256) returns (uint256)) returns (function (uint256) returns (uint256)) {
    return lam (x: uint256) -> uint256 {
        return first(base) + second(x);
    };
}

contract ClosureFactoryCallableCapture {
    base: uint256;

    // #[send(5)]
    function set(value: uint256) public {
        base = value;
    }

    // #[(1) -> 12]
    function f(x: uint256) public returns (uint256) {
        let g = addThen(base, double);
        return g(x);
    }

    // The captured function is a closure with its own captured local.
    // #[(1, 3) -> 9]
    function withLocal(x: uint256, offset: uint256) public returns (uint256) {
        let g = addThen(base, lam (y: uint256) -> uint256 {
                return y + offset;
            });
        return g(x);
    }

    // base = 5, shifted = 10, result = 2 * (10 + 1).
    // #[(1) -> 22]
    function prefix(x: uint256) public returns (uint256) {
        let g = shiftThen(base, double);
        return g(x);
    }

    // Both assignments run at base = 5, giving 2 * (5 + 1 + 2 + 1) = 18.
    // #[(1) -> 18]
    function assignedLocal(x: uint256) public returns (uint256) {
        let g = adjustThen(base, double);
        return g(x);
    }

    // Assembly adds 4 to the local, giving 2 * (5 + 4 + 1) = 20.
    // #[(1) -> 20]
    function assemblyLocal(x: uint256) public returns (uint256) {
        let g = shiftInAssembly(base, double);
        return g(x);
    }

    // The closure doubles the base and triples the input, giving 2 * 5 + 3 * 1 = 13.
    // #[(1) -> 13]
    function twoCallables(x: uint256) public returns (uint256) {
        let g = combine(base, double, triple);
        return g(x);
    }

    // The field is read when the closure is built, not when it is called.
    // #[(1) -> 12]
    function readAtConstruction(x: uint256) public returns (uint256) {
        let g = addThen(base, double);
        base = 100;
        let result = g(x);
        base = 5;
        return result;
    }
}
