pragma solcore;

import * from std;
import * from std.dispatch;
import { sload, sstore } from std.opcodes;

type Map = mapping(uint256 => uint256);

enum ByIndex {
    ByIndex(storage<Map>)
}
impl LValueIdxAccess<(ByIndex, uint256), storage<Map>> {
    function lookup(pair: (ByIndex, uint256)) returns (storage<Map>) {
        match (pair) {
            case (ByIndex(ref), k) {
                return ref;
            }
        }
    }
}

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

function put<a, b>(p: a, v: b) where a: CanStore<b>, a: CanWrite<b> {
    CanStore.store(p, v);
}

function missingWrite<a, b>(p: a, v: b) where a: CanStore<b> {
    CanStore.store(p, v);
}

contract C {
    m: Map;
    n: Map;
    nested: mapping(uint256 => Map);
    record: Record;

    constructor() {
        m = n;
    }

    function unused() {
        m = n;
    }
    function claimed() where storage<Map>: CanWrite<storage<Map>> {
        m = n;
    }
    function claimedCall() where storage<Map>: CanWrite<storage<Map>> {
        put(m, n);
    }
    function conditional() public {
        if (false) {
            m = n;
        }
    }
    function element(k: uint256) public {
        nested[k] = n;
    }
    function alias(k: uint256) public {
        let ref = nested;
        ref[k] = n;
    }
    function custom(k: uint256) public {
        let x = ByIndex(m);
        x[k] = n;
    }

    function member() public {
        record.entries = mapping(7);
    }
    function localMember() public {
        let rec: Record = record;
        rec.entries = mapping(7);
    }
    function memberRef() public {
        record.entries = n;
    }
    function store() public {
        CanStore.store(m, n);
    }
    function write() public {
        CanWrite.write(m, n);
    }
    function assign() public {
        Assign.assign(m, n);
    }
    function helper() public {
        assignRef(m, n);
    }
    function generic() public {
        put(m, n);
    }
    function methodValue() public {
        let f: function (storage<Map>, storage<Map>) returns (()) = CanStore.store;
        f(m, n);
    }
    function push() public {
        let a: storage<array<Map>> = storage(7);
        ArrayPush.push(a, m);
    }
}
