pragma solcore;

enum Marker {
    Only
}
type Static = comptime<word>;

function pair() returns (((), ())) {
    let p: ((), ());
    return p;
}

function generic<T>() returns (T) {
    let t: T;
    return t;
}

function unused() returns (word) {
    let x: comptime<word>;
    return 0;
}

function later() returns (word) {
    let x: Static;
    x = 1;
    return x;
}

function singleton() returns (Marker) {
    let x: comptime<Marker>;
    return x;
}

function unreachable() {
    assembly {
        stop()
    }
    let x: comptime<()>;
}
