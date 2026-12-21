pragma solcore;

// Bindings that are not of `comptime` type: an assignment to them is not
// refused by the comptime assignment rule (SC0257), and runs as before. Reads
// of bindings of `comptime` type without an annotation (a copy, a pattern
// name, an `integer`) run as before.
import * from std;
import * from std.dispatch;

enum Pair {
    Pair(word, word)
}

enum Box<a> {
    Box(a)
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}

// A parameter of a function with a `comptime` result is not itself `comptime`.
function staticFrom(x: word) returns (comptime<word>) {
    x = 3;
    return x;
}

contract ComptimeAssignmentPins {
    // A name bound by a pattern over a `comptime` scrutinee is `comptime`:
    // passed to a `comptime` parameter, also nested, and captured.
    // #[(5) -> 9]
    function patternRead(input: uint256) public returns (uint256) {
        let b: comptime<Pair> = Pair(4, 5);
        match (b) {
            case (Pair(n, m)) {
                return uint256(takeStatic(n) + m);
            }
        }
    }

    // #[(5) -> 3]
    function patternNestedRead(input: uint256) public returns (uint256) {
        let b: comptime<Box<Pair>> = Box(Pair(1, 2));
        match (b) {
            case (Box(Pair(x, y))) {
                return uint256(takeStatic(x) + takeStatic(y));
            }
        }
    }

    // #[(5) -> 4]
    function patternCapture(input: uint256) public returns (uint256) {
        let b: comptime<Pair> = Pair(4, 5);
        match (b) {
            case (Pair(n, m)) {
                let g: function () returns (word) = lam () -> word {
                    return n;
                };
                return uint256(g());
            }
        }
    }

    // A name bound over a runtime scrutinee is a runtime local.
    // #[(5) -> 5]
    function runtimePatternWrite(input: uint256) public returns (uint256) {
        let r: Pair = Pair(Typedef.rep(input), 2);
        match (r) {
            case (Pair(n, m)) {
                n = 3;
                return uint256(n + m);
            }
        }
    }

    // A runtime `let` that shadows a `comptime` name is its own binding.
    // #[(5) -> 7]
    function shadowWrite(input: uint256) public returns (uint256) {
        let p: comptime<word> = 1;
        {
            let p: word = 2;
            p = Typedef.rep(input);
            p += 2;
            return uint256(p);
        }
    }

    // #[(5) -> 4]
    function runtimeLocal(input: uint256) public returns (uint256) {
        let x: word = Typedef.rep(input);
        x = 3;
        x += 1;
        return uint256(x);
    }

    // A `let` without annotation, initialized from a `comptime` value, read.
    // #[(5) -> 2]
    function unannotatedCopy(input: uint256) public returns (uint256) {
        let p: comptime<word> = 1;
        let q = p;
        return uint256(takeStatic(q) + 1);
    }

    // A runtime copy of a `comptime` value is written as any runtime local.
    // #[(5) -> 8]
    function annotatedCopy(input: uint256) public returns (uint256) {
        let p: comptime<word> = 1;
        let q: word = p;
        q = 3;
        q += Typedef.rep(input);
        return uint256(q);
    }

    // #[(5) -> 4]
    function integerRead(input: uint256) public returns (uint256) {
        let i: integer = 3;
        let j = integerAdd(i, 1);
        return uint256(wordFromInteger(j));
    }

    // #[(5) -> 3]
    function staticResultParam(input: uint256) public returns (uint256) {
        return uint256(takeStatic(staticFrom(1)));
    }

    // A Yul `let` declares a new Yul variable; the source binding is unchanged.
    // #[(5) -> 4]
    function yulLetShadow(input: uint256) public returns (uint256) {
        let p: comptime<word> = 1;
        let r: word = 0;
        assembly {
            let p := 3
            r := add(p, 1)
        }
        return uint256(r);
    }
}
