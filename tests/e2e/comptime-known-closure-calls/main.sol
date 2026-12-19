pragma solcore;

// The call of a known closure is reduced while compiling: a `let`-bound
// lambda never assigned again, called directly, in a function evaluated while
// compiling or with `comptime` parameters.
import * from std;
import * from std.dispatch;

function takeStatic(comptime s: word) returns (word) {
    return s;
}
function captureParam(comptime p: word) returns (word) {
    let g: function () returns (word) = lam () -> word {
        return p;
    };
    return g();
}
function captureParamWithRuntime(comptime p: word, v: word) returns (word) {
    let g: function () returns (word) = lam () -> word {
        return p;
    };
    return g() + v;
}
function resultCapture() returns (comptime<word>) {
    let p: comptime<word> = 1;
    let g: function () returns (word) = lam () -> word {
        return p;
    };
    return g();
}
function resultNoCapture() returns (comptime<word>) {
    let g: function (word) returns (word) = lam (y: word) -> word {
        return y + 1;
    };
    return g(1);
}
function escapes(comptime p: word) returns (function (word) returns (word)) {
    return lam (y: word) -> word {
        return y + p;
    };
}
function runtimeCapture(comptime n: word, v: word) returns (word) {
    let g: function () returns (word) = lam () -> word {
        return n + v;
    };
    return g();
}
function staticCapture(comptime p: word) returns (word) {
    let g: function () returns (word) = lam () -> word {
        return takeStatic(p);
    };
    return g();
}

contract ComptimeKnownClosureCalls {
    // #[(5) -> 8]
    function captureOfParam(input: uint256) public returns (uint256) {
        return uint256(captureParam(3) + Typedef.rep(input));
    }

    // #[(5) -> 8]
    function captureWithRuntimeArgument(input: uint256) public returns (uint256) {
        return uint256(captureParamWithRuntime(3, Typedef.rep(input)));
    }

    // #[(5) -> 6]
    function comptimeResultCapture(input: uint256) public returns (uint256) {
        let r: word = resultCapture();
        return uint256(r + Typedef.rep(input));
    }

    // #[(5) -> 7]
    function comptimeResultNoCapture(input: uint256) public returns (uint256) {
        let r: word = resultNoCapture();
        return uint256(r + Typedef.rep(input));
    }

    // #[(5) -> 11]
    function lambdaIntoComptimeLet(input: uint256) public returns (uint256) {
        let g: function (word) returns (word) = lam (y: word) -> word {
            return y * 2;
        };
        let c: comptime<word> = g(3);
        return uint256(takeStatic(c) + Typedef.rep(input));
    }

    // #[(5) -> 8]
    function lambdaEscapesToRuntime(input: uint256) public returns (uint256) {
        let g: function (word) returns (word) = escapes(3);
        return uint256(g(Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function lambdaCapturesRuntime(input: uint256) public returns (uint256) {
        return uint256(runtimeCapture(2, Typedef.rep(input)));
    }

    // #[(5) -> 8]
    function captureAtStaticPosition(input: uint256) public returns (uint256) {
        return uint256(staticCapture(3) + Typedef.rep(input));
    }
}
