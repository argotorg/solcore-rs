pragma solcore;

// A name bound by a pattern over a scrutinee of `comptime` type has type
// `comptime<F>` for its component's type `F`, nested patterns and tuples
// included; over a runtime scrutinee it keeps the component's type.
enum Pair {
    Pair(word, word)
}

enum Box<a> {
    Box(a)
}

function main(input: word) returns (word) {
    let b: comptime<Pair> = Pair(4, 5);
    match (b) {
        case (Pair(sn, sm)) {
            let x: word = sn;
        }
    }
    let nested: comptime<Box<Pair>> = Box(Pair(1, 2));
    match (nested) {
        case (Box(Pair(nx, ny))) {
            let x: word = nx;
        }
    }
    match (nested) {
        case (Box(whole)) {
            let x: Pair = whole;
        }
    }
    let tuple: comptime<(word, word)> = (1, 2);
    match (tuple) {
        case ((tv, tw)) {
            let x: word = tv;
        }
    }
    let r: Pair = Pair(input, 2);
    match (r) {
        case (Pair(rn, rm)) {
            let x: word = rn;
        }
    }
    return input;
}
