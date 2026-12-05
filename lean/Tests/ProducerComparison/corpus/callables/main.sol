pragma solcore;
function localCall(x: word) returns (word) {
    let f = lam (y: word) -> word { return y; };
    return f(x);
}

function empty() returns (bool) {
    let b: bool;
    return b;
}
