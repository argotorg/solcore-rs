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
trait CanWrite<slot, value> {
    function write(p: slot, v: value);
}
trait CanStore<slot, value> {
    function load(p: slot) returns (value);
    function clear(p: slot);
}

impl CanWrite<storage<word>, word> {
    function write(p: storage<word>, v: word) {
        match (p) {
            case storage(slot) {
                assembly {
                    sstore(slot, v)
                }
            }
        }
    }
}
impl CanStore<storage<word>, word> {
    function load(p: storage<word>) returns (word) {
        return 0;
    }
    function clear(p: storage<word>) {
        CanWrite.write(p, 0);
    }
}

enum Box {
    Box(word)
}
