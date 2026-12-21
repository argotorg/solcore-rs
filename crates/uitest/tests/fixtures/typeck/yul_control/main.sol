pragma solcore;

function outside() {
    assembly {
        break
        if 1 {
            continue
        }
    }
}

function regions() {
    assembly {
        for {
            if 1 {
                break
            }
        } 0 {
            continue
        } {}
        for {
            continue
        } 0 {
            if 1 {
                break
            }
        } {}
        for {} 1 {} {
            function f() {
                continue
                break
            }
            for {
                break
            } 1 {
                continue
            } {}
        }
    }
}

function leaves(n: word) {
    assembly {
        function done() {
            leave
        }
        leave
    }
    assembly {
        switch n
        case 0 {
            leave
        }
        for {} n {} {
            leave
        }
    }
}

function sourceLoops(c: bool) {
    while (c) {
        assembly {
            break
        }
    }
    for (; c;) {
        assembly {
            if 1 {
                continue
            }
        }
    }
}

function readAfterLocalLeave() returns (word) {
    let x: word;
    assembly {
        function done() {
            leave
        }
        done()
    }
    return x;
}
