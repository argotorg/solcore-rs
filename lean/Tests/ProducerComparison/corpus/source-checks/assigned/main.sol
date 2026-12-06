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

enum Marker {
    Here
}
type Alias = Marker;
function marker(p: Alias) returns (word) {
    return 1;
}
function inferredMarker() returns (word) {
    let p;
    return marker(p);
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

function nestedMatch(c: bool, d: bool) returns (word) {
    let x: word;
    match (c) {
        case true {
            if (d) {
                assembly {
                    stop()
                }
            } else {
                x = 1;
            }
        }
        case false {
            x = 2;
        }
    }
    return x;
}

function nestedLoops(c: bool, d: bool) returns (word) {
    let x: word;
    for (x = 0; c; x += 1) {
        for (; d;) {
            if (c) {
                break;
            }
            continue;
        }
        if (d) {
            continue;
        }
        let f = lam () -> word {
            return x;
        };
        x = f();
        break;
    }
    return x;
}

function assemblyPaths(n: word) returns (word) {
    let x: word;
    let y: word;
    assembly {
        function pair(v) -> a, b {
            a := v
            b := v
        }
        for {
            x, y := pair(n)
        } n {
            y := add(y, 1)
        } {
            if x {
                break
            }
            continue
        }
        switch n
        case 0 {
            x := y
        }
        default {
            revert(0, 0)
        }
    }
    return x;
}

function switchOrHalt(n: word) returns (word) {
    let x: word;
    assembly {
        switch n
        case 0 {
            stop()
        }
        case 1 {
            invalid()
        }
        case 2 {
            selfdestruct(n)
        }
        case 3 {
            return (0, 0)
        }
        default {
            x := n
        }
    }
    return x;
}

function shadow(n: word) returns (word) {
    let x: word;
    {
        let x: word;
        x = n;
    }
    assembly {
        {
            let x := n
            pop(x)
        }
        x := n
        {
            let x := x
            pop(x)
        }
        function onlyYul(x) -> y {
            y := x
        }
    }
    return x;
}

function earlyExits(c: bool) {
    let x: word;
    for (; c; x += 1) {
        for (; c;) {
            continue;
        }
        break;
    }
    if (c) {
        return;
    } else {
        x = 1;
    }
    assembly {
        pop(x)
    }
}

function leaves(n: word) returns (word) {
    let x: word;
    assembly {
        switch n
        case 0 {
            stop()
        }
        default {
            x := n
        }
    }
    return x;
}
