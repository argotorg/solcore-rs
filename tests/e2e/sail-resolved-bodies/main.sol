pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
import { int8 } from std.signed;

type W = word;
type Words = array<word>;
type WordBuffer = DynArray<word>;

function captured(x: word) returns (word) {
    let f = lam () -> word {
        return x;
    };
    return f();
}

function aliased(x: W) returns (word) {
    let y: W = x;
    return y;
}

function minimum() returns (int8) {
    return -128;
}

function increment(a: word[], i: word) {
    a[i] += 1;
}

function next() returns (word) {
    let n: word;
    assembly {
        n := add(sload(9), 1)
        sstore(9, n)
    }
    return n;
}

enum Table {
    T
}
impl LValueIdxAccess<(Table, word), storage<word>> {
    function lookup(x: (Table, word)) returns (storage<word>) {
        match (x) {
            case (_, i) {
                return Typedef.abs(i + 20);
            }
        }
    }
}
impl RValueIdxAccess<(Table, word), word> {
    function lookup(x: (Table, word)) returns (word) {
        return 40;
    }
}

function bump(t: Table) {
    t[next()] += 7;
}

function length(a: storage<array<word>>) returns (uint256) {
    return a.length;
}

function converted() returns (memory<string>) {
    return concatLit("a", "b");
}

trait Parent<t> {
    function value(x: t) returns (word);
}
trait Child<t> where t: Parent {
    function callParent(x: t) returns (word);
}
impl Parent<Table> {
    function value(x: Table) returns (word) {
        return 23;
    }
}
impl Child<Table> {
    function callParent(x: Table) returns (word) {
        return Parent.value(x);
    }
}

struct Cell {
    n: word;
}

// #[scenario("resolved_bodies")]
// #[deploy(0x) -> success]
// #[raw(0x99888151, label = "closureResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000005)]
// #[raw(0x4c18fe86, label = "aliasResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000003)]
// #[raw(0xc043a254, label = "signedResult()") -> success(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80)]
// #[raw(0x4a37bcbb, label = "memoryResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0x408329ba, label = "customResult()") -> success(0x000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xbc1ac048, label = "lengthResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000002)]
// #[raw(0xf8063828, label = "aliasIndexResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000005)]
// #[raw(0xee88298f, label = "sliceResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000004)]
// #[raw(0x09f7d637, label = "fieldResult()") -> success(0x000000000000000000000000000000000000000000000000000000000000000c)]
// #[raw(0x9eb48cfd, label = "stringResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000002)]
// #[raw(0x1ddbe70d, label = "evidenceResult()") -> success(0x0000000000000000000000000000000000000000000000000000000000000017)]
contract Written {
    cell: Cell;
    xs: array<word>;

    function setCell(v: word) {
        cell.n = v;
    }

    function closureResult() public returns (word) {
        return captured(5);
    }
    function aliasResult() public returns (word) {
        return aliased(3);
    }
    function signedResult() public returns (word) {
        return Typedef.rep(minimum());
    }
    function memoryResult() public returns (word) {
        let a: word[] = new word[](1);
        increment(a, 0);
        return a[0];
    }
    function customResult() public returns (word, word) {
        bump(Table.T);
        let stored: word;
        let calls: word;
        assembly {
            stored := sload(21)
            calls := sload(9)
        }
        return (stored, calls);
    }
    function lengthResult() public returns (uint256) {
        xs = [wordFromInteger(2), wordFromInteger(3)];
        return length(xs);
    }
    function aliasIndexResult() public returns (word) {
        xs = [wordFromInteger(4)];
        let p: storage<Words> = xs;
        p[0] += 1;
        let a: memory<WordBuffer> = new word[](1);
        a[0] += p[0];
        return a[0];
    }
    function sliceResult() public returns (word) {
        let a: word[] = [wordFromInteger(1), wordFromInteger(4)];
        return a[1:][0];
    }
    function fieldResult() public returns (word) {
        setCell(12);
        return cell.n;
    }
    function stringResult() public returns (word) {
        return strlen(converted());
    }
    function evidenceResult() public returns (word) {
        return Child.callParent(Table.T);
    }
}
