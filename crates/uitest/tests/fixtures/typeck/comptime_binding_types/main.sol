pragma solcore;

// Bindings of `comptime` type without a `comptime` annotation: a `let` whose
// initializer is of `comptime` type, a `let` or a parameter of a type known
// only while compiling (`integer`, `string`), and a name bound by a pattern
// over a scrutinee of `comptime` type. Every assignment to one is refused
// (SC0257); reading one, and copying it into a runtime binding, is not.
import * from std;

struct P {
    x: word;
    y: word;
}
enum Pair {
    Pair(word, word)
}
enum Box<a> {
    Box(a)
}
type StaticPair = comptime<Pair>;

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function makePair() returns (comptime<Pair>) {
    return Pair(4, 5);
}

// (a) A `let` without annotation, initialized from a `comptime` value.
function copies(input: word) returns (word) {
    let p: comptime<word> = 1;
    let q = p;
    q = 3;
    q += 1;
    assembly {
        q := 4
    }
    let s: comptime<P> = P(1, 2);
    let t = s;
    t.x = 3;
    let u = makePair();
    u = Pair(1, 2);
    let f: function () returns (word) = lam () -> word {
        q = input;
        return 0;
    };
    return takeStatic(q) + takeStatic(t.y) + f();
}

// (b) A `let` or a parameter of `integer` or `string` type.
function comptimeOnly(n: integer, s: string) returns (word) {
    n = integerAdd(n, 1);
    s = "cde";
    let i: integer = 3;
    i = 4;
    i += 1;
    let j = integerAdd(i, 1);
    j = 5;
    let t: string = "ab";
    t = "cd";
    let g: function (integer) returns (word) = lam (k: integer) -> word {
        k = 2;
        i = 7;
        return wordFromInteger(k);
    };
    return wordFromInteger(i) + strlenLit(t) + g(1);
}

// (c) A name bound by a pattern over a scrutinee of `comptime` type.
function patterns(input: word, comptime c: Pair, d: StaticPair) returns (word) {
    let b: comptime<Pair> = Pair(4, 5);
    match (b) {
        case (Pair(n, m)) {
            n = 3;
            m += input;
            assembly {
                n := 5
            }
        }
    }
    let bb: comptime<Box<P>> = Box(P(1, 2));
    match (bb) {
        case (Box(s)) {
            s.x = input;
        }
    }
    let nested: comptime<Box<Pair>> = Box(Pair(1, 2));
    match (nested) {
        case (Box(Pair(x, y))) {
            y = 3;
        }
    }
    match (makePair()) {
        case (Pair(n, m)) {
            n = input;
        }
    }
    match (c) {
        case (Pair(n, m)) {
            n = 1;
        }
    }
    match (d) {
        case (Pair(n, m)) {
            m = 2;
        }
    }
    let tuple: comptime<(word, word)> = (1, 2);
    match (tuple) {
        case ((v, w)) {
            v = 9;
        }
    }
    return 0;
}

// Accepted: reads, copies into a runtime binding, `takeStatic` of a pattern
// name (also nested), a capture, and a runtime binding written as before.
function accepted(input: word) returns (word) {
    let p: comptime<word> = 1;
    let q = p;
    let r: word = p;
    r = input;
    r += 1;
    let i: integer = 3;
    let j = integerAdd(i, 1);
    let total: word = takeStatic(q) + wordFromInteger(j) + r;
    let b: comptime<Pair> = Pair(4, 5);
    match (b) {
        case (Pair(n, m)) {
            let g: function () returns (word) = lam () -> word {
                return n;
            };
            let copy: word = m;
            copy = input;
            total = total + takeStatic(n) + g() + copy;
        }
    }
    let nested: comptime<Box<Pair>> = Box(Pair(1, 2));
    match (nested) {
        case (Box(Pair(x, y))) {
            total = total + takeStatic(x) + takeStatic(y);
        }
    }
    let runtime: Pair = Pair(input, 2);
    match (runtime) {
        case (Pair(n, m)) {
            n = 3;
            total = total + n + m;
        }
    }
    return total;
}
