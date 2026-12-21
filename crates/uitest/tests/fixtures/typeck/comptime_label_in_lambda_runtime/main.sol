pragma solcore;

function five(comptime n: word) returns (comptime<word>) {
    return n;
}

function mk(v: word) returns (word) {
    let h = lam (v: word) -> word {
        match (v) {
            case comptime five(v) {
                return 1;
            }
            default {
                return 2;
            }
        }
    };
    return h(v);
}

function apply(x: word) returns (word) {
    return mk(x);
}
