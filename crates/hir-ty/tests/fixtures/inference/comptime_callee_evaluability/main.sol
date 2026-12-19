pragma solcore;

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function identity(x: word) returns (word) {
    return x;
}

function selfCall(x: word) returns (word) {
    return selfCall(x);
}

function looping(x: word) returns (word) {
    for (let i: word = x; false;) {}
    return x;
}

function viaLoop(x: word) returns (word) {
    return looping(x);
}

function ping(x: word) returns (word) {
    return pong(x);
}

function pong(x: word) returns (word) {
    return ping(x);
}

function evaluable() returns (word) {
    let a: comptime<word> = identity(1);
    let b: comptime<word> = selfCall(1);
    return takeStatic(identity(2));
}

function loopCallee() returns (word) {
    return takeStatic(looping(1));
}

function transitiveLoop() returns (word) {
    return takeStatic(viaLoop(1));
}

function mutualRecursion() returns (word) {
    return takeStatic(ping(1));
}
