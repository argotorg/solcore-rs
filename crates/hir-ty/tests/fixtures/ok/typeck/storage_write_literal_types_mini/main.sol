pragma solcore;

enum storage<t> {
    storage(word)
}
trait CanWrite<a, b> {
    function write(r: a, v: b);
}
impl<t> CanWrite<storage<t>, t> {
    function write(r: storage<t>, v: t) {}
}

enum uint256 {
    uint256(word)
}
impl Int<uint256> {
    function fromInteger(comptime x: integer) returns (uint256) {
        return uint256(0);
    }
}

enum uint8 {
    uint8(word)
}
impl Int<uint8> {
    function fromInteger(comptime x: integer) returns (uint8) {
        return uint8(0);
    }
}

enum int8 {
    int8(word)
}
impl Int<int8> {
    function fromInteger(comptime x: integer) returns (int8) {
        return int8(0);
    }
}

contract C {
    w: word;
    u: uint256;
    n: uint8;
    s: int8;
    function set() {
        w = 8;
        u = 8;
        n = 8;
        s = 8;
    }
    function main() returns (word) {
        return 0;
    }
}
