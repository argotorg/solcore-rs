pragma solcore;
pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;

import { Generic } from std.Generic;

enum storage<t> {
    storage(word)
}
trait StorageDeriving<self> {}
trait StorageSize<self> {}
trait CanWrite<slot, value> {}
trait CanStore<slot, value> {
    function store(p: slot, v: value) where slot: CanWrite<value>;
}

impl CanWrite<storage<word>, word> {}
enum Box {
    Box(word)
}
