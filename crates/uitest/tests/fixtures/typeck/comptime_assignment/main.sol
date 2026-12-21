pragma solcore;

// An assignment whose root is a binding of `comptime` type is refused at
// checking (SC0257), once, at the assignment: a `let` annotated `comptime<T>`
// (also through an alias) or a `comptime` parameter, in every spelling.
import * from std;

type Static = comptime<word>;
struct P {
    x: word;
    y: word;
}
struct Q {
    inner: P;
    z: word;
}
type StaticP = comptime<P>;

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function lets(input: word) returns (word) {
    let p: comptime<word> = 1;
    p = 3;
    let a: Static = 1;
    a = 3;
    p += 3;
    p -= 1;
    p *= 2;
    p ~=;
    assembly {
        p := 3
        if 1 {
            a := 4
        }
    }
    if (input == 5) {
        p = 4;
    }
    if (false) {
        p = input;
    }
    return takeStatic(p) + takeStatic(a);
}

function fields() returns (word) {
    let s: comptime<P> = P(1, 2);
    s.x = 3;
    let t: StaticP = P(1, 2);
    t.y += 3;
    let q: comptime<Q> = Q(P(1, 2), 3);
    q.inner.x = 5;
    q.inner.y ~=;
    return takeStatic(s.x) + takeStatic(t.y) + takeStatic(q.inner.x);
}

function params(comptime p: word, a: Static, comptime s: P) returns (word) {
    p = 3;
    a += 1;
    s.x = 4;
    assembly {
        p := 5
    }
    return takeStatic(p) + takeStatic(a) + takeStatic(s.x);
}

function lambdas() returns (word) {
    let p: comptime<word> = 1;
    let f: function () returns (word) = lam () -> word {
        p = 3;
        return 0;
    };
    let g: function (word) returns (word) = lam (comptime x: word) -> word {
        x = 3;
        return x;
    };
    let h: function (word) returns (word) = lam (x: Static) -> word {
        x = 4;
        return x;
    };
    return takeStatic(p) + f() + g(1) + h(1);
}

function lambdaFields() returns (word) {
    let s: comptime<P> = P(1, 2);
    let f: function () returns (word) = lam () -> word {
        s.x = 3;
        return 0;
    };
    let g: function (P) returns (word) = lam (comptime t: P) -> word {
        t.y = 3;
        return 0;
    };
    let h: function (P) returns (word) = lam (t: StaticP) -> word {
        t.y += 3;
        return 0;
    };
    return f() + g(P(1, 2)) + h(P(1, 2));
}

function staticResult() returns (comptime<word>) {
    let p: comptime<word> = 1;
    p = 3;
    return p;
}
