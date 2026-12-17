pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;

import { Generic } from std.Generic;

trait StorageDeriving<self> {}
trait StorageSize<self> {}
trait CanStore<slot, value> {}

enum storage<ty> {
    storage(word)
}

impl StorageSize<word> {}
impl<t> StorageSize<storage<t>> {}
impl CanStore<storage<word>, word> {}

enum Point {
    Point(word, word)
}
// `storage<t>` holds a word, so `Recursive` names itself without containing
// itself; its Generic representation still mentions it.
enum Recursive {
    Recursive(storage<Recursive>)
}
