pragma solcore;
pragma no-generic-instance-for ReadOnly;

import * from std;
import * from std.Generic;
import * from std.StorageGeneric;

struct ReadOnly {
    value: word;
}
impl StorageSize<ReadOnly> {
    function size(p: Proxy<ReadOnly>) returns (word) {
        return 1;
    }
}
impl CanStore<storage<ReadOnly>, ReadOnly> {
    function load(p: storage<ReadOnly>) returns (ReadOnly) {
        return ReadOnly(0);
    }
    function store(p: storage<ReadOnly>, v: ReadOnly) where storage<ReadOnly>: CanWrite<ReadOnly> {
        CanWrite.write(p, v);
    }
}

struct Wrapper {
    item: ReadOnly;
}

function read(p: storage<Wrapper>) returns (Wrapper) {
    return CanStore.load(p);
}
function unused(p: storage<Wrapper>, v: Wrapper) {
    CanWrite.write(p, v);
}
