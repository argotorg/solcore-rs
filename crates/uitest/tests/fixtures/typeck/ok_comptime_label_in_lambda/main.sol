pragma solcore;

function five(comptime n: word) returns (comptime<word>) {
    return n;
}

function mk() returns (function (word) returns (word)) {
    return lam (x: word) -> word {
        match (x) {
            case comptime five(5) {
                return 1;
            }
            default {
                return 2;
            }
        }
    };
}

function main() returns (word) {
    let g = mk();
    return g(5);
}
