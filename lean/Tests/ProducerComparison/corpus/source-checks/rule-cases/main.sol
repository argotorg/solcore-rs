pragma solcore;
import * from std;

function sum(a: word, b: word) returns (word) {
    let res;
    assembly {
        res := add(a, b)
    }
    return res;
}

function both(c: bool) returns (word) {
    let s: word;
    match (c) {
        case true {
            s = 1;
        }
        case false {
            s = 2;
        }
    }
    return s;
}

function proxyValue<T>(p: Proxy<T>) returns (word) {
    return 1;
}

function proxy<T>() returns (word) {
    let p: Proxy<T>;
    return proxyValue(p);
}

function early(c: bool) returns (word) {
    let x;
    if (c) {
        x = 1;
        return x;
    }
    return 0;
}

function loopInit(n: word) returns (word) {
    let x;
    for (x = 0; x < n; x = x + 1) {}
    return x;
}

function unused() returns (word) {
    let x: word;
    return 0;
}

function direct() returns (word) {
    let x: word;
    return x;
}

function branch(c: bool) returns (word) {
    let x;
    if (c) {
        x = 1;
    }
    return x;
}

function loopBody(n: word) returns (word) {
    let x;
    for (let i = 0; i < n; i = i + 1) {
        x = i;
    }
    return x;
}

function selfRead() {
    let x: word;
    x = x + 1;
}

function compound() {
    let x: word;
    x += 1;
}

function closure() {
    let x: word;
    let f = lam () -> word {
        return x;
    };
}

function assemblyRead() {
    let x: word;
    assembly {
        mstore(0, x)
    }
}

function assemblyIf(a: word) returns (word) {
    let x;
    assembly {
        if a {
            x := 1
        }
    }
    return x;
}

function partialSwitch(a: word) returns (word) {
    let x;
    assembly {
        switch a
        case 0 {
            x := 1
        }
    }
    return x;
}

function generic<T>() returns (T) {
    let t: T;
    return t;
}
