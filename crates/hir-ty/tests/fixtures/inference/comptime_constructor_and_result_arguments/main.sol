pragma solcore;

struct P {
    x: word;
    y: word;
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function takeP(comptime p: P) returns (word) {
    return p.x;
}

function plus(n: word, v: word) returns (comptime<word>) {
    return n;
}

function runtimeConstructor(input: word) returns (word) {
    return takeP(P(1, input));
}

function runtimeResultArgument(input: word) returns (word) {
    return takeStatic(plus(input, 1));
}

function knownConstructor(input: word) returns (word) {
    let k: comptime<word> = 4;
    return takeP(P(k, 2));
}

function knownResultArgument(input: word) returns (word) {
    let k: comptime<word> = 4;
    return takeStatic(plus(k, 1));
}
