pragma solcore;
import * from std;

enum Table { table(word) }
enum Ref { ref(word) }
impl LValueIdxAccess<(Table, word), Ref> {
    function lookup(pair: (Table, word)) returns (Ref) {
        match (pair) { case (Table.table(slot), i) { return Ref.ref(slot + i); } }
    }
}
impl RValueIdxAccess<(Table, word), word> {
    function lookup(pair: (Table, word)) returns (word) {
        match (pair) {
            case (Table.table(slot), i) {
                let atSlot = slot + i;
                let value: word;
                assembly { value := sload(atSlot) }
                return value;
            }
        }
    }
}
impl CanWrite<Ref, word> {
    function write(r: Ref, x: word) {
        match (r) { case Ref.ref(slot) { assembly { sstore(slot, x) } } }
    }
}
impl CanStore<Ref, word> {
    function load(r: Ref) returns (word) { return 91; }
    function store(r: Ref, x: word) where Ref: CanWrite<word> { CanWrite.write(r, x); }
}

function next() returns (word) {
    let n: word;
    assembly { n := add(sload(0), 1) sstore(0, n) }
    return n;
}

function custom() returns (word) {
    let t = Table.table(32);
    t[next()] += 7;
    let one: word = 1;
    return t[one];
}

function explicit() returns (word) {
    let t = Table.table(32);
    let i = next();
    let r: Ref = lidx(t, i);
    let old: word = ridx(t, i);
    assignRef(r, old + 7);
    let one: word = 1;
    return ridx(t, one);
}
