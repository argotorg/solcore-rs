pragma solcore;
import * from std;

struct Point {
    x: word;
    y: word;
}
struct Box {
    inner: Point;
    flag: word;
}
enum Choice {
    Held(Point)
}
function update(p: Point) returns (word) {
    p.x = 1;
    return p.x;
}
function local(v: word) returns (word) {
    let p = Point(v, 2);
    p.y = 3;
    return p.x + p.y;
}
function nested(v: word) returns (word) {
    let a = Box(Point(v, 2), 3);
    a.inner.y = 4;
    return a.inner.x + a.inner.y + a.flag;
}
function compound(c: Point) returns (word) {
    c.x += 1;
    return c.x;
}
function copyFirst(c: Point) returns (word) {
    let d = c;
    c.x = 1;
    return d.x * 10 + c.x;
}
function caller(c: Point) returns (word) {
    let updated = update(c);
    return c.x * 10 + updated;
}
function captured(p: Point) returns (word) {
    let f: function () returns (word) = lam () -> word {
        p.x += 1;
        return p.x;
    };
    p.x = 9;
    let a: word = f();
    let b: word = f();
    return a * 100 + b * 10 + p.x;
}
function fromPattern(b: Choice) returns (word) {
    match (b) {
        case Choice.Held(p) {
            p.x += 2;
            return p.x;
        }
    }
}
function tick() returns (word) {
    assembly {
        sstore(0, add(sload(0), 1))
    }
    return 3;
}
function once(p: Point) returns (word) {
    p.x += tick();
    let count: word;
    assembly {
        count := sload(0)
    }
    return p.x * 10 + count;
}
function capturedLocal(v: word) returns (word) {
    let p = Point(v, 2);
    let f: function () returns (word) = lam () -> word {
        p.x += 1;
        return p.x;
    };
    p.x = 9;
    let a: word = f();
    let b: word = f();
    return 100 * a + 10 * b + p.x;
}

struct Pair<a, b> {
    first: a;
    second: b;
}
type Row = Pair<word, word>;
function replace<a, b>(p: Pair<a, b>, value: b) returns (Pair<a, b>) {
    p.second = value;
    return p;
}
function generic(p: Row) returns (word) {
    let q = replace(p, 8);
    return q.first + q.second;
}
function twice(p: Point) returns (word) {
    p.x ~=;
    p.x ~=;
    return p.x;
}

function input(offset: word) returns (word) {
    let v: word;
    assembly {
        v := calldataload(offset)
    }
    return v;
}
// #[scenario("value_struct_member_write")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007, label = "parameter") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000007, label = "local") -> success(0x000000000000000000000000000000000000000000000000000000000000000a)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000007, label = "nested") -> success(0x000000000000000000000000000000000000000000000000000000000000000e)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000007, label = "compound") -> success(0x0000000000000000000000000000000000000000000000000000000000000008)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000007, label = "copy") -> success(0x0000000000000000000000000000000000000000000000000000000000000047)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000007, label = "caller") -> success(0x0000000000000000000000000000000000000000000000000000000000000047)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000007, label = "captured parameter") -> success(0x0000000000000000000000000000000000000000000000000000000000000379)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000007, label = "pattern") -> success(0x0000000000000000000000000000000000000000000000000000000000000009)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000007, label = "one effect") -> success(0x0000000000000000000000000000000000000000000000000000000000000065)]
// #[raw(0x00000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000007, label = "captured local") -> success(0x0000000000000000000000000000000000000000000000000000000000000379)]
// #[raw(0x000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000007, label = "generic and alias") -> success(0x000000000000000000000000000000000000000000000000000000000000000f)]
// #[raw(0x000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000007, label = "unary complement twice") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract Entry {
    function main() returns (word) {
        assembly {
            mstore(0x40, memoryguard(0x80))
        }
        let v: word = input(32);
        let which: word = input(0);
        let result: word = 0;
        if (which == 0) {
            result = update(Point(v, 2));
        }
        if (which == 1) {
            result = local(v);
        }
        if (which == 2) {
            result = nested(v);
        }
        if (which == 3) {
            result = compound(Point(v, 2));
        }
        if (which == 4) {
            result = copyFirst(Point(v, 2));
        }
        if (which == 5) {
            result = caller(Point(v, 2));
        }
        if (which == 6) {
            result = captured(Point(v, 2));
        }
        if (which == 7) {
            result = fromPattern(Choice.Held(Point(v, 2)));
        }
        if (which == 8) {
            result = once(Point(v, 2));
        }

        if (which == 9) {
            result = capturedLocal(v);
        }
        if (which == 10) {
            result = generic(Pair(v, 2));
        }
        if (which == 11) {
            result = twice(Point(v, 2));
        }
        assembly {
            mstore(0, result)
            return (0, 32)
        }
        return result;
    }
}
