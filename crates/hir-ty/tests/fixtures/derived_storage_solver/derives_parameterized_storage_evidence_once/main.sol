pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;

import { Generic } from std.Generic;

trait StorageDeriving<self> {}
trait StorageSize<self> {}
trait CanStore<slot, value> {}
trait CanWrite<slot, value> {}

enum storage<ty> {
    storage(word)
}

impl StorageSize<word> {}
impl CanStore<storage<word>, word> {}
impl CanWrite<storage<word>, word> {}

enum Box<a> {
    Box(a)
}
