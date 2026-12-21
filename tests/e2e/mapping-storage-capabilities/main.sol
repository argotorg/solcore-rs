pragma solcore;

import * from std;
import * from std.dispatch;
import { sload, sstore } from std.opcodes;
import { Pair } from pair;

type Map = mapping(uint256 => uint256);

function read<a, b>(p: a) returns (b) where a: CanStore<b> {
    return CanStore.load(p);
}
function put<a, b>(p: a, v: b) where a: CanStore<b>, a: CanWrite<b> {
    CanStore.store(p, v);
}
function setEntry(p: storage<Map>, k: uint256) {
    p[k] = 42;
}

// This layout stores a tag for the whole record. Copying the record invokes
// its own writer. Updating its mapping member individually is a static error.
struct Record {
    entries: Map;
}
impl StorageSize<Record> {
    function size(p: Proxy<Record>) returns (word) {
        return 1;
    }
}
impl CanStore<storage<Record>, Record> {
    function load(p: storage<Record>) returns (Record) {
        return Record(mapping(sload(Typedef.rep(p))));
    }
    function store(p: storage<Record>, v: Record) where storage<Record>: CanWrite<Record> {
        CanWrite.write(p, v);
    }
}
impl CanWrite<storage<Record>, Record> {
    function write(p: storage<Record>, v: Record) {
        sstore(Typedef.rep(p), Typedef.rep(v.entries));
    }
}

contract Capabilities {
    m: Map;
    n: Map;
    original: Record;
    copy: Record;

    // #[(5) -> 42]
    function references(k: uint256) public returns (uint256) {
        let t = n;
        t = m;
        let f: function (storage<Map>) returns (storage<Map>) = CanStore.load;
        let r: storage<Map> = read(f(t));
        setEntry(r, k);
        return m[k];
    }

    // #[(42) -> 42]
    function genericWrite(v: uint256) public returns (uint256) {
        let cell: storage<uint256> = storage(17);
        put(cell, v);
        return CanStore.load(cell);
    }

    // #[(42) -> 42]
    function derivedWrite(v: uint256) public returns (uint256) {
        let cell: storage<Pair> = storage(18);
        let f: function (storage<Pair>, Pair) returns (()) = CanStore.store;
        f(cell, Pair(v, uint256(0)));
        let pair: Pair = CanStore.load(cell);
        return pair.first;
    }

    // #[() -> 7]
    function copyRecord() public returns (uint256) {
        original = Record(mapping(7));
        copy = original;
        original = Record(mapping(9));
        return uint256(Typedef.rep(copy.entries));
    }
}
