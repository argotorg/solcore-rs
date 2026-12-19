pragma solcore;

contract Id1 {
    function id(x: word) returns (word) {
        return x;
    }

    function nid(x: word) returns (word) {
        return id(x);
    }

    function const(x: word, y: word) returns (word) {
        return x;
    }

    function main() public returns (word) {
        return const(nid(42), id(1));
    }
}
