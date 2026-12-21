pragma solcore;

// A data constructor's value is known exactly when all its arguments are: a
// constructor with a runtime argument at a compile-time position is refused at
// checking (SC0241, SC0240). Every argument of a function with a `comptime`
// result is read while compiling: a runtime argument is refused at the call
// (SC0240), also when the parameter is not declared `comptime`.
import * from std;

struct P {
    x: word;
    y: word;
}
enum E {
    A,
    B
}
enum Box<a> {
    Box(a)
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}
function takeP(comptime p: P) returns (word) {
    return p.x;
}
function twice(comptime n: word, v: word) returns (comptime<word>) {
    return n * 2;
}
function plus(n: word, v: word) returns (comptime<word>) {
    return n + v;
}
function code(e: E) returns (word) {
    match (e) {
        case (E.A) {
            return 1;
        }
        case (E.B) {
            return 2;
        }
    }
}

// Refused: a runtime argument.
function refused(input: word) returns (word) {
    let p: comptime<P> = P(input, 2);
    let q = takeP(P(1, input));
    let r = twice(2, input);
    let s: comptime<word> = plus(input, 1);
    return p.x + q + r + s + takeStatic(plus(1, input));
}

// Refused: a runtime field of an aggregate that also holds a lambda (the
// specialize audit fixtures `runtime_fields_in_callable_aggregates_*`).
function aggregateParam(input: word) returns (word) {
    let boxed = Box((lam () -> word {
                return input;
            }, input));
    match (boxed) {
        case (Box((invoke, payload))) {
            return takeStatic(payload);
        }
    }
}
function aggregateLet(input: word) returns (word) {
    let boxed = Box((lam () -> word {
                return input;
            }, input));
    match (boxed) {
        case (Box((invoke, payload))) {
            let copy: comptime<word> = payload;
            return copy;
        }
    }
}

// Accepted: every argument known.
function accepted(input: word) returns (word) {
    let k: comptime<word> = 4;
    let p: comptime<P> = P(1, 2);
    let q = takeP(P(k, 3));
    let e: comptime<E> = E.B;
    let r = twice(2, 3) + plus(k, 1);
    return p.x + q + r + takeStatic(plus(1, 2)) + code(e) + input;
}
