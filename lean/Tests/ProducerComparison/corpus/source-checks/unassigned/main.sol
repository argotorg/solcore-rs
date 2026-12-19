pragma solcore;
import * from std;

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

function loopPost(c: bool) {
    let x: word;
    for (; c; x += 1) {
        for (; c;) {
            break;
        }
        if (c) {
            continue;
        }
        x = 1;
    }
}

function nestedMatch(c: bool, d: bool) returns (word) {
    let x: word;
    match (c) {
        case true {
            if (d) {
                x = 1;
            }
        }
        case false {
            x = 2;
        }
    }
    return x;
}

function assemblyPost(n: word) {
    let x: word;
    assembly {
        for {} n {
            pop(x)
        } {
            if n {
                continue
            }
            x := n
        }
    }
}

function loopCapture(c: bool) {
    let x: word;
    for (; c;) {
        let f = lam () -> word {
            assembly {
                x := 1
            }
            return 0;
        };
        x = 1;
    }
}

function shadow() returns (word) {
    let x: word;
    {
        let x: word = 1;
    }
    assembly {
        let x := 2
        pop(x)
    }
    return x;
}

function multiRead() {
    let x: word;
    let y: word;
    assembly {
        function pair(v) -> a, b {
            a := v
            b := v
        }
        x, y := pair(y)
    }
}

struct Cell {
    value: word;
}
function writeField() {
    let cell: Cell;
    cell.value = 1;
}

function writeIndex(i: uint256, v: uint256) {
    let xs: uint256[];
    xs[i] = v;
}

function shortCircuit(c: bool) returns (bool) {
    let x: bool;
    return c && x;
}

function stops() {
    assembly {
        stop()
    }
}
function afterCall() returns (word) {
    let x: word;
    stops();
    return x;
}

function nestedCapture() {
    let x: word;
    let f = lam () {
        let g = lam () -> word {
            return x;
        };
    };
}

function innerLocal() {
    let f = lam () -> word {
        let inside: word;
        return inside;
    };
}

enum Choice {
    A,
    B
}
function choice() returns (Choice) {
    let c: Choice;
    return c;
}

function partialChoice(c: bool) returns (word) {
    let x: word;
    return c ? x : 0;
}

function closureWrite() returns (word) {
    let x: word;
    let f = lam () {
        x = 1;
    };
    return x;
}

function bodyWriteBeforePost(c: bool) {
    let x: word;
    for (; c; x += 1) {
        x = 1;
    }
}
