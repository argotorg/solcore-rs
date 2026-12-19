pragma solcore;

enum storage<t> {
    storage(word)
}

trait CanStore<a, b> {
    function load(r: a) returns (b);
}
impl CanStore<storage<word>, word> {
    function load(r: storage<word>) returns (word) {
        return 0;
    }
}

contract C {
    x: word;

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
