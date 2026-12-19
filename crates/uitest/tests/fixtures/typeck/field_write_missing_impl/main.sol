pragma solcore;

enum storage<t> {
    storage(word)
}

trait CanWrite<a, b> {
    function write(r: a, v: b);
}

impl CanWrite<storage<bool>, bool> {
    function write(r: storage<bool>, v: bool) {}
}

contract C {
    x: word = 8;

    function setx() {
        x = 8;
    }

    function viaLocal() {
        let v = 8;
        x = v;
    }

    function main() returns (word) {
        return 0;
    }
}
